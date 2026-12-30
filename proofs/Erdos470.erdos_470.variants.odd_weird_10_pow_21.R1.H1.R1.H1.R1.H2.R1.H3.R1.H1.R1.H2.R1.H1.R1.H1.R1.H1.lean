import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

def caseMult (_C : Case) : ℕ := 16

def caseMinM (_C : Case) : ℕ := 2079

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
  lower : 7 ≤ C.p ∧ 11 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 26
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 11 ≤ C.q) ∧ g ≤ 26 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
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
  by_cases h : 26 < p
  · exact reserve_at (a:=1) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz; omega)
  · exact reserve_at (a:=3) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz; have := hm.lower.2; omega)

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

def case7_11 : Case := ⟨7,11,[2, 5, 6, 26]⟩
def casesList := [case7_11]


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

theorem chooseCase {p' q' : ℕ} (hcond : p' = 7) (hq_eq : q' = 11) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case7_11, List.mem_cons_self, hcond, hq_eq⟩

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
    have h : 2079 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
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
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 7) (hq_eq : q = 11) (hi1 : i = 1) (rep : LastSingle ((t,e)::xs))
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
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (hn5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (hn49b : ¬ 49 ∣ b)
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
      clear h7b h11b; omega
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
private def seed7_11_pl : PLift (Seeded case7_11) := ⟨
  start (g:=26) (k:=148) (n:=744) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 27, 33, 63]) (D:=[77, 99, 189, 231]) (by decide +kernel)⟩
theorem seed7_11 : Seeded case7_11 := seed7_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_8_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 89 15 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_8 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 89 15 = true := boot7_11_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_9_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 3 193 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_9 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 3 193 = true := boot7_11_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_10_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 14 199 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_10 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 14 199 = true := boot7_11_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_11_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 12 227 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_11 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 12 227 = true := boot7_11_bo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_12_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 16 251 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_12 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 16 251 = true := boot7_11_bo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_13_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 35 283 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_13 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 35 283 = true := boot7_11_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_14_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 45 353 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_14 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 45 353 = true := boot7_11_bo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 75 443 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_15 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 75 443 = true := boot7_11_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 164 593 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_16 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 164 593 = true := boot7_11_bo_16_pl.down

theorem boot7_11_bc_17 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 92 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_8 boot7_11_bo_9

theorem boot7_11_bc_18 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 106 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_17 boot7_11_bo_10

theorem boot7_11_bc_19 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 118 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_18 boot7_11_bo_11

theorem boot7_11_bc_20 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 134 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_19 boot7_11_bo_12

theorem boot7_11_bc_21 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 169 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_20 boot7_11_bo_13

theorem boot7_11_bc_22 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 214 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_21 boot7_11_bo_14

theorem boot7_11_bc_23 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 289 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_22 boot7_11_bo_15

theorem boot7_11_bc_24 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 27027 53760) 453 15 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_23 boot7_11_bo_16

theorem boot7_11_bt_7 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (13+2) 27027 53760 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_24

theorem boot7_11_bh1_6 : (Nat.ble 220000000000 27027 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (13+2) 27027 53760) = true := or_right_true boot7_11_bt_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_25_pl : PLift (powLoop 13 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (13+2)) 29 27027 53760 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_25 : powLoop 13 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (13+2)) 29 27027 53760 3840 = true := boot7_11_bh2_25_pl.down

theorem boot7_11_bp13_5 : powLoop 13 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (13+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_6 boot7_11_bh2_25

theorem boot7_11_bo_4 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 13 = true := testOdd_one (or_right_true boot7_11_bp13_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_26_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 15 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_26 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 15 = true := boot7_11_bo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_31_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 20 19 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_31 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 20 19 = true := boot7_11_bo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_32_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 59 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_32 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 59 = true := boot7_11_bo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_33_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 61 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_33 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 61 = true := boot7_11_bo_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_34_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 67 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_34 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 67 = true := boot7_11_bo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_35_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 71 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_35 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 71 = true := boot7_11_bo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_36_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 73 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_36 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 73 = true := boot7_11_bo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_37_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 77 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_37 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 77 = true := boot7_11_bo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_38_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 79 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_38 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 79 = true := boot7_11_bo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_39_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 83 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_39 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 83 = true := boot7_11_bo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_40_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 89 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_40 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 1 89 = true := boot7_11_bo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_41_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 91 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_41 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 91 = true := boot7_11_bo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_42_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 97 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_42 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 2 97 = true := boot7_11_bo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_43_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 101 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_43 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 3 101 = true := boot7_11_bo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_44_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 10 107 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_44 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 10 107 = true := boot7_11_bo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_45_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 53 127 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_45 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 53 127 = true := boot7_11_bo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_46_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 22 233 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_46 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 22 233 = true := boot7_11_bo_46_pl.down

theorem boot7_11_bc_47 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 21 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_31 boot7_11_bo_32

theorem boot7_11_bc_48 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 24 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_47 boot7_11_bo_33

theorem boot7_11_bc_49 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 26 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_48 boot7_11_bo_34

theorem boot7_11_bc_50 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 27 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_49 boot7_11_bo_35

theorem boot7_11_bc_51 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 29 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_50 boot7_11_bo_36

theorem boot7_11_bc_52 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 30 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_51 boot7_11_bo_37

theorem boot7_11_bc_53 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 32 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_52 boot7_11_bo_38

theorem boot7_11_bc_54 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 35 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_53 boot7_11_bo_39

theorem boot7_11_bc_55 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 36 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_54 boot7_11_bo_40

theorem boot7_11_bc_56 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 39 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_55 boot7_11_bo_41

theorem boot7_11_bc_57 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 41 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_56 boot7_11_bo_42

theorem boot7_11_bc_58 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 44 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_57 boot7_11_bo_43

theorem boot7_11_bc_59 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 54 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_58 boot7_11_bo_44

theorem boot7_11_bc_60 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 107 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_59 boot7_11_bo_45

theorem boot7_11_bc_61 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 35343 69120) 129 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_60 boot7_11_bo_46

theorem boot7_11_bt_30 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2) 35343 69120 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_61

theorem boot7_11_bh1_29 : (Nat.ble 220000000000 35343 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2) 35343 69120) = true := or_right_true boot7_11_bt_30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_65_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 600831 1178880) 36 19 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_65 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 600831 1178880) 36 19 = true := boot7_11_bo_65_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_66_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 600831 1178880) 114 91 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_66 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 600831 1178880) 114 91 = true := boot7_11_bo_66_pl.down

theorem boot7_11_bc_67 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 600831 1178880) 150 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_65 boot7_11_bo_66

theorem boot7_11_bt_64 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2) 600831 1178880 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_67

theorem boot7_11_bh1_63 : (Nat.ble 220000000000 600831 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2) 600831 1178880) = true := or_right_true boot7_11_bt_64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_68_pl : PLift (powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 28 600831 1178880 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_68 : powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 28 600831 1178880 3840 = true := boot7_11_bh2_68_pl.down

theorem boot7_11_bh2_62 : powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 29 35343 69120 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_63 boot7_11_bh2_68

theorem boot7_11_bp17_28 : powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_29 boot7_11_bh2_62

theorem boot7_11_bo_27 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 17 = true := testOdd_one (or_right_true boot7_11_bp17_28)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_73_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 11 21 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_73 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 11 21 = true := boot7_11_bo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_74_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_74 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 43 = true := boot7_11_bo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_75_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 47 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_75 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 47 = true := boot7_11_bo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_76_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_76 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 49 = true := boot7_11_bo_76_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_81_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2093553 4147200) 111 55 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_81 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2093553 4147200) 111 55 = true := boot7_11_bo_81_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_82_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2093553 4147200) 124 277 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_82 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2093553 4147200) 124 277 = true := boot7_11_bo_82_pl.down

theorem boot7_11_bc_83 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2093553 4147200) 235 55 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_81 boot7_11_bo_82

theorem boot7_11_bt_80 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2) 2093553 4147200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_83

theorem boot7_11_bh1_79 : (Nat.ble 220000000000 2093553 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2) 2093553 4147200) = true := or_right_true boot7_11_bt_80

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_84_pl : PLift (powLoop 53 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2)) 29 2093553 4147200 76800 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_84 : powLoop 53 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2)) 29 2093553 4147200 76800 = true := boot7_11_bh2_84_pl.down

theorem boot7_11_bp53_78 : powLoop 53 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_79 boot7_11_bh2_84

theorem boot7_11_bo_77 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 53 = true := testOdd_one (or_right_true boot7_11_bp53_78)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_85_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 55 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_85 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 55 = true := boot7_11_bo_85_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_90_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2330559 4608000) 68 61 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_90 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2330559 4608000) 68 61 = true := boot7_11_bo_90_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_91_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2330559 4608000) 122 197 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_91 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2330559 4608000) 122 197 = true := boot7_11_bo_91_pl.down

theorem boot7_11_bc_92 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2330559 4608000) 190 61 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_90 boot7_11_bo_91

theorem boot7_11_bt_89 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (59+2) 2330559 4608000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_92

theorem boot7_11_bh1_88 : (Nat.ble 220000000000 2330559 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (59+2) 2330559 4608000) = true := or_right_true boot7_11_bt_89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_93_pl : PLift (powLoop 59 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (59+2)) 29 2330559 4608000 76800 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_93 : powLoop 59 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (59+2)) 29 2330559 4608000 76800 = true := boot7_11_bh2_93_pl.down

theorem boot7_11_bp59_87 : powLoop 59 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (59+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_88 boot7_11_bh2_93

theorem boot7_11_bo_86 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 59 = true := testOdd_one (or_right_true boot7_11_bp59_87)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_98_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2409561 4761600) 64 63 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_98 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2409561 4761600) 64 63 = true := boot7_11_bo_98_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_99_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2409561 4761600) 115 191 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_99 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2409561 4761600) 115 191 = true := boot7_11_bo_99_pl.down

theorem boot7_11_bc_100 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2409561 4761600) 179 63 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_98 boot7_11_bo_99

theorem boot7_11_bt_97 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (61+2) 2409561 4761600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_100

theorem boot7_11_bh1_96 : (Nat.ble 220000000000 2409561 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (61+2) 2409561 4761600) = true := or_right_true boot7_11_bt_97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_101_pl : PLift (powLoop 61 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (61+2)) 29 2409561 4761600 76800 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_101 : powLoop 61 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (61+2)) 29 2409561 4761600 76800 = true := boot7_11_bh2_101_pl.down

theorem boot7_11_bp61_95 : powLoop 61 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (61+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_96 boot7_11_bh2_101

theorem boot7_11_bo_94 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 61 = true := testOdd_one (or_right_true boot7_11_bp61_95)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_102_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 63 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_102 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 63 = true := boot7_11_bo_102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_107_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2646567 5222400) 55 69 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_107 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2646567 5222400) 55 69 = true := boot7_11_bo_107_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_108_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2646567 5222400) 98 179 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_108 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2646567 5222400) 98 179 = true := boot7_11_bo_108_pl.down

theorem boot7_11_bc_109 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2646567 5222400) 153 69 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_107 boot7_11_bo_108

theorem boot7_11_bt_106 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (67+2) 2646567 5222400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_109

theorem boot7_11_bh1_105 : (Nat.ble 220000000000 2646567 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (67+2) 2646567 5222400) = true := or_right_true boot7_11_bt_106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_110_pl : PLift (powLoop 67 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (67+2)) 29 2646567 5222400 76800 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_110 : powLoop 67 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (67+2)) 29 2646567 5222400 76800 = true := boot7_11_bh2_110_pl.down

theorem boot7_11_bp67_104 : powLoop 67 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (67+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_105 boot7_11_bh2_110

theorem boot7_11_bo_103 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 67 = true := testOdd_one (or_right_true boot7_11_bp67_104)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_111_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 69 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_111 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 69 = true := boot7_11_bo_111_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_116_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2804571 5529600) 53 73 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_116 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2804571 5529600) 53 73 = true := boot7_11_bo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_117_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2804571 5529600) 88 179 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_117 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2804571 5529600) 88 179 = true := boot7_11_bo_117_pl.down

theorem boot7_11_bc_118 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2804571 5529600) 141 73 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_116 boot7_11_bo_117

theorem boot7_11_bt_115 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (71+2) 2804571 5529600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_118

theorem boot7_11_bh1_114 : (Nat.ble 220000000000 2804571 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (71+2) 2804571 5529600) = true := or_right_true boot7_11_bt_115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_119_pl : PLift (powLoop 71 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (71+2)) 29 2804571 5529600 76800 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_119 : powLoop 71 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (71+2)) 29 2804571 5529600 76800 = true := boot7_11_bh2_119_pl.down

theorem boot7_11_bp71_113 : powLoop 71 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (71+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_114 boot7_11_bh2_119

theorem boot7_11_bo_112 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 71 = true := testOdd_one (or_right_true boot7_11_bp71_113)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_124_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2883573 5683200) 68 75 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_124 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2883573 5683200) 68 75 = true := boot7_11_bo_124_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_125_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2883573 5683200) 67 211 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_125 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2883573 5683200) 67 211 = true := boot7_11_bo_125_pl.down

theorem boot7_11_bc_126 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2883573 5683200) 135 75 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_124 boot7_11_bo_125

theorem boot7_11_bt_123 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (73+2) 2883573 5683200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_126

theorem boot7_11_bh1_122 : (Nat.ble 220000000000 2883573 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (73+2) 2883573 5683200) = true := or_right_true boot7_11_bt_123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_127_pl : PLift (powLoop 73 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (73+2)) 29 2883573 5683200 76800 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_127 : powLoop 73 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (73+2)) 29 2883573 5683200 76800 = true := boot7_11_bh2_127_pl.down

theorem boot7_11_bp73_121 : powLoop 73 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (73+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_122 boot7_11_bh2_127

theorem boot7_11_bo_120 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 73 = true := testOdd_one (or_right_true boot7_11_bp73_121)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_128_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 75 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_128 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 75 = true := boot7_11_bo_128_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_129_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 79 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_129 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 2 79 = true := boot7_11_bo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_130_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 3 83 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_130 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 3 83 = true := boot7_11_bo_130_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_131_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 89 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_131 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 1 89 = true := boot7_11_bo_131_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_132_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 5 91 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_132 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 5 91 = true := boot7_11_bo_132_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_133_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 4 101 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_133 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 4 101 = true := boot7_11_bo_133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_134_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 27 109 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_134 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 27 109 = true := boot7_11_bo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_135_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 45 163 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_135 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 45 163 = true := boot7_11_bo_135_pl.down

theorem boot7_11_bc_136 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 13 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_73 boot7_11_bo_74

theorem boot7_11_bc_137 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 14 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_136 boot7_11_bo_75

theorem boot7_11_bc_138 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 16 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_137 boot7_11_bo_76

theorem boot7_11_bc_139 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 17 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_138 boot7_11_bo_77

theorem boot7_11_bc_140 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 19 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_139 boot7_11_bo_85

theorem boot7_11_bc_141 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 20 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_140 boot7_11_bo_86

theorem boot7_11_bc_142 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 21 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_141 boot7_11_bo_94

theorem boot7_11_bc_143 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 23 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_142 boot7_11_bo_102

theorem boot7_11_bc_144 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 24 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_143 boot7_11_bo_103

theorem boot7_11_bc_145 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 25 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_144 boot7_11_bo_111

theorem boot7_11_bc_146 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 26 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_145 boot7_11_bo_112

theorem boot7_11_bc_147 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 27 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_146 boot7_11_bo_120

theorem boot7_11_bc_148 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 29 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_147 boot7_11_bo_128

theorem boot7_11_bc_149 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 31 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_148 boot7_11_bo_129

theorem boot7_11_bc_150 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 34 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_149 boot7_11_bo_130

theorem boot7_11_bc_151 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 35 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_150 boot7_11_bo_131

theorem boot7_11_bc_152 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 40 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_151 boot7_11_bo_132

theorem boot7_11_bc_153 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 44 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_152 boot7_11_bo_133

theorem boot7_11_bc_154 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 71 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_153 boot7_11_bo_134

theorem boot7_11_bc_155 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 39501 76800) 116 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_154 boot7_11_bo_135

theorem boot7_11_bt_72 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2) 39501 76800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_155

theorem boot7_11_bh1_71 : (Nat.ble 220000000000 39501 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2) 39501 76800) = true := or_right_true boot7_11_bt_72

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_159_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 750519 1463040) 65 21 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_159 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 750519 1463040) 65 21 = true := boot7_11_bo_159_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_160_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 750519 1463040) 45 151 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_160 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 750519 1463040) 45 151 = true := boot7_11_bo_160_pl.down

theorem boot7_11_bc_161 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 750519 1463040) 110 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_159 boot7_11_bo_160

theorem boot7_11_bt_158 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2) 750519 1463040 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_161

theorem boot7_11_bh1_157 : (Nat.ble 220000000000 750519 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2) 750519 1463040) = true := or_right_true boot7_11_bt_158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_162_pl : PLift (powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 28 750519 1463040 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_162 : powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 28 750519 1463040 3840 = true := boot7_11_bh2_162_pl.down

theorem boot7_11_bh2_156 : powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 29 39501 76800 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_157 boot7_11_bh2_162

theorem boot7_11_bp19_70 : powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_71 boot7_11_bh2_156

theorem boot7_11_bo_69 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 19 = true := testOdd_one (or_right_true boot7_11_bp19_70)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_163_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_163 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 21 = true := boot7_11_bo_163_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_168_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_168 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 25 = true := boot7_11_bo_168_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_169_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_169 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 31 = true := boot7_11_bo_169_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_174_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1769229 3502080) 67 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_174 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1769229 3502080) 67 39 = true := boot7_11_bo_174_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_175_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1769229 3502080) 159 173 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_175 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1769229 3502080) 159 173 = true := boot7_11_bo_175_pl.down

theorem boot7_11_bc_176 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1769229 3502080) 226 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_174 boot7_11_bo_175

theorem boot7_11_bt_173 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2) 1769229 3502080 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_176

theorem boot7_11_bh1_172 : (Nat.ble 220000000000 1769229 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2) 1769229 3502080) = true := or_right_true boot7_11_bt_173

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_177_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 29 1769229 3502080 92160 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_177 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 29 1769229 3502080 92160 = true := boot7_11_bh2_177_pl.down

theorem boot7_11_bp37_171 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 30 47817 92160 92160 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_172 boot7_11_bh2_177

theorem boot7_11_bo_170 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 37 = true := testOdd_one (or_right_true boot7_11_bp37_171)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_178_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_178 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 39 = true := boot7_11_bo_178_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_183_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1960497 3870720) 47 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_183 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1960497 3870720) 47 43 = true := boot7_11_bo_183_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_184_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1960497 3870720) 127 137 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_184 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1960497 3870720) 127 137 = true := boot7_11_bo_184_pl.down

theorem boot7_11_bc_185 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1960497 3870720) 174 43 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_183 boot7_11_bo_184

theorem boot7_11_bt_182 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2) 1960497 3870720 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_185

theorem boot7_11_bh1_181 : (Nat.ble 220000000000 1960497 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2) 1960497 3870720) = true := or_right_true boot7_11_bt_182

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_186_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 29 1960497 3870720 92160 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_186 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 29 1960497 3870720 92160 = true := boot7_11_bh2_186_pl.down

theorem boot7_11_bp41_180 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 30 47817 92160 92160 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_181 boot7_11_bh2_186

theorem boot7_11_bo_179 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 41 = true := testOdd_one (or_right_true boot7_11_bp41_180)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_191_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2056131 4055040) 41 45 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_191 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2056131 4055040) 41 45 = true := boot7_11_bo_191_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_192_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2056131 4055040) 117 127 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_192 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2056131 4055040) 117 127 = true := boot7_11_bo_192_pl.down

theorem boot7_11_bc_193 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2056131 4055040) 158 45 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_191 boot7_11_bo_192

theorem boot7_11_bt_190 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2) 2056131 4055040 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_193

theorem boot7_11_bh1_189 : (Nat.ble 220000000000 2056131 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2) 2056131 4055040) = true := or_right_true boot7_11_bt_190

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_194_pl : PLift (powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2)) 29 2056131 4055040 92160 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_194 : powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2)) 29 2056131 4055040 92160 = true := boot7_11_bh2_194_pl.down

theorem boot7_11_bp43_188 : powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2)) 30 47817 92160 92160 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_189 boot7_11_bh2_194

theorem boot7_11_bo_187 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 43 = true := testOdd_one (or_right_true boot7_11_bp43_188)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_195_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 45 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_195 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 45 = true := boot7_11_bo_195_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_200_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2247399 4423680) 50 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_200 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2247399 4423680) 50 49 = true := boot7_11_bo_200_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_201_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2247399 4423680) 86 149 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_201 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2247399 4423680) 86 149 = true := boot7_11_bo_201_pl.down

theorem boot7_11_bc_202 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2247399 4423680) 136 49 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_200 boot7_11_bo_201

theorem boot7_11_bt_199 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (47+2) 2247399 4423680 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_202

theorem boot7_11_bh1_198 : (Nat.ble 220000000000 2247399 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (47+2) 2247399 4423680) = true := or_right_true boot7_11_bt_199

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_203_pl : PLift (powLoop 47 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (47+2)) 29 2247399 4423680 92160 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_203 : powLoop 47 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (47+2)) 29 2247399 4423680 92160 = true := boot7_11_bh2_203_pl.down

theorem boot7_11_bp47_197 : powLoop 47 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (47+2)) 30 47817 92160 92160 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_198 boot7_11_bh2_203

theorem boot7_11_bo_196 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 47 = true := testOdd_one (or_right_true boot7_11_bp47_197)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_208_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2343033 4608000) 49 51 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_208 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2343033 4608000) 49 51 = true := boot7_11_bo_208_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_209_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2343033 4608000) 78 149 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_209 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2343033 4608000) 78 149 = true := boot7_11_bo_209_pl.down

theorem boot7_11_bc_210 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2343033 4608000) 127 51 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_208 boot7_11_bo_209

theorem boot7_11_bt_207 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (49+2) 2343033 4608000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_210

theorem boot7_11_bh1_206 : (Nat.ble 220000000000 2343033 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (49+2) 2343033 4608000) = true := or_right_true boot7_11_bt_207

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_211_pl : PLift (powLoop 49 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (49+2)) 29 2343033 4608000 92160 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_211 : powLoop 49 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (49+2)) 29 2343033 4608000 92160 = true := boot7_11_bh2_211_pl.down

theorem boot7_11_bp49_205 : powLoop 49 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (49+2)) 30 47817 92160 92160 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_206 boot7_11_bh2_211

theorem boot7_11_bo_204 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 49 = true := testOdd_one (or_right_true boot7_11_bp49_205)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_212_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 51 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_212 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 51 = true := boot7_11_bo_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_217_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2534301 4976640) 68 55 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_217 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2534301 4976640) 68 55 = true := boot7_11_bo_217_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_218_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2534301 4976640) 45 191 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_218 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2534301 4976640) 45 191 = true := boot7_11_bo_218_pl.down

theorem boot7_11_bc_219 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2534301 4976640) 113 55 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_217 boot7_11_bo_218

theorem boot7_11_bt_216 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2) 2534301 4976640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_219

theorem boot7_11_bh1_215 : (Nat.ble 220000000000 2534301 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2) 2534301 4976640) = true := or_right_true boot7_11_bt_216

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_220_pl : PLift (powLoop 53 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2)) 29 2534301 4976640 92160 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_220 : powLoop 53 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2)) 29 2534301 4976640 92160 = true := boot7_11_bh2_220_pl.down

theorem boot7_11_bp53_214 : powLoop 53 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (53+2)) 30 47817 92160 92160 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_215 boot7_11_bh2_220

theorem boot7_11_bo_213 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 1 53 = true := testOdd_one (or_right_true boot7_11_bp53_214)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_221_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 55 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_221 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 55 = true := boot7_11_bo_221_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_222_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 61 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_222 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 61 = true := boot7_11_bo_222_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_223_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 2 67 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_223 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 2 67 = true := boot7_11_bo_223_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_224_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 71 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_224 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 71 = true := boot7_11_bo_224_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_225_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 77 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_225 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 3 77 = true := boot7_11_bo_225_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_226_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 7 83 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_226 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 7 83 = true := boot7_11_bo_226_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_227_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 15 97 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_227 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 15 97 = true := boot7_11_bo_227_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_228_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 35 127 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_228 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 35 127 = true := boot7_11_bo_228_pl.down

theorem boot7_11_bc_229 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 6 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_168 boot7_11_bo_169

theorem boot7_11_bc_230 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 7 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_229 boot7_11_bo_170

theorem boot7_11_bc_231 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 8 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_230 boot7_11_bo_178

theorem boot7_11_bc_232 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 9 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_231 boot7_11_bo_179

theorem boot7_11_bc_233 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 10 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_232 boot7_11_bo_187

theorem boot7_11_bc_234 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 11 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_233 boot7_11_bo_195

theorem boot7_11_bc_235 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 12 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_234 boot7_11_bo_196

theorem boot7_11_bc_236 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 13 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_235 boot7_11_bo_204

theorem boot7_11_bc_237 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 14 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_236 boot7_11_bo_212

theorem boot7_11_bc_238 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 15 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_237 boot7_11_bo_213

theorem boot7_11_bc_239 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 18 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_238 boot7_11_bo_221

theorem boot7_11_bc_240 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 21 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_239 boot7_11_bo_222

theorem boot7_11_bc_241 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 23 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_240 boot7_11_bo_223

theorem boot7_11_bc_242 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 26 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_241 boot7_11_bo_224

theorem boot7_11_bc_243 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 29 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_242 boot7_11_bo_225

theorem boot7_11_bc_244 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 36 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_243 boot7_11_bo_226

theorem boot7_11_bc_245 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 51 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_244 boot7_11_bo_227

theorem boot7_11_bc_246 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 47817 92160) 86 25 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_245 boot7_11_bo_228

theorem boot7_11_bt_167 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2) 47817 92160 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_246

theorem boot7_11_bh1_166 : (Nat.ble 220000000000 47817 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2) 47817 92160) = true := or_right_true boot7_11_bt_167

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh1_248_pl : PLift ((Nat.ble 220000000000 1099791 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2) 1099791 2123520) = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh1_248 : (Nat.ble 220000000000 1099791 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2) 1099791 2123520) = true := boot7_11_bh1_248_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_249_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 28 1099791 2123520 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_249 : powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 28 1099791 2123520 3840 = true := boot7_11_bh2_249_pl.down

theorem boot7_11_bh2_247 : powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 29 47817 92160 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_248 boot7_11_bh2_249

theorem boot7_11_bp23_165 : powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_166 boot7_11_bh2_247

theorem boot7_11_bo_164 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 23 = true := testOdd_one (or_right_true boot7_11_bp23_165)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_250_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_250 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 25 = true := boot7_11_bo_250_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_259_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1869021 3686400) 49 33 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_259 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1869021 3686400) 49 33 = true := boot7_11_bo_259_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_260_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1869021 3686400) 117 131 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_260 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1869021 3686400) 117 131 = true := boot7_11_bo_260_pl.down

theorem boot7_11_bc_261 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 1869021 3686400) 166 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_259 boot7_11_bo_260

theorem boot7_11_bt_258 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (31+2) 1869021 3686400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_261

theorem boot7_11_bh1_257 : (Nat.ble 220000000000 1869021 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (31+2) 1869021 3686400) = true := or_right_true boot7_11_bt_258

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_262_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (31+2)) 29 1869021 3686400 115200 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_262 : powLoop 31 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (31+2)) 29 1869021 3686400 115200 = true := boot7_11_bh2_262_pl.down

theorem boot7_11_bp31_256 : powLoop 31 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (31+2)) 30 60291 115200 115200 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_257 boot7_11_bh2_262

theorem boot7_11_bo_255 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 1 31 = true := testOdd_one (or_right_true boot7_11_bp31_256)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_263_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_263 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 2 33 = true := boot7_11_bo_263_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_268_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2230767 4377600) 62 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_268 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2230767 4377600) 62 39 = true := boot7_11_bo_268_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_269_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2230767 4377600) 81 163 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_269 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2230767 4377600) 81 163 = true := boot7_11_bo_269_pl.down

theorem boot7_11_bc_270 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2230767 4377600) 143 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_268 boot7_11_bo_269

theorem boot7_11_bt_267 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2) 2230767 4377600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_270

theorem boot7_11_bh1_266 : (Nat.ble 220000000000 2230767 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2) 2230767 4377600) = true := or_right_true boot7_11_bt_267

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_271_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 29 2230767 4377600 115200 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_271 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 29 2230767 4377600 115200 = true := boot7_11_bh2_271_pl.down

theorem boot7_11_bp37_265 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 30 60291 115200 115200 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_266 boot7_11_bh2_271

theorem boot7_11_bo_264 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 1 37 = true := testOdd_one (or_right_true boot7_11_bp37_265)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_272_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_272 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 1 39 = true := boot7_11_bo_272_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_277_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2471931 4838400) 62 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_277 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2471931 4838400) 62 43 = true := boot7_11_bo_277_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_278_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2471931 4838400) 58 167 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_278 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2471931 4838400) 58 167 = true := boot7_11_bo_278_pl.down

theorem boot7_11_bc_279 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2471931 4838400) 120 43 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_277 boot7_11_bo_278

theorem boot7_11_bt_276 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2) 2471931 4838400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_279

theorem boot7_11_bh1_275 : (Nat.ble 220000000000 2471931 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2) 2471931 4838400) = true := or_right_true boot7_11_bt_276

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_280_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 29 2471931 4838400 115200 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_280 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 29 2471931 4838400 115200 = true := boot7_11_bh2_280_pl.down

theorem boot7_11_bp41_274 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 30 60291 115200 115200 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_275 boot7_11_bh2_280

theorem boot7_11_bo_273 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 1 41 = true := testOdd_one (or_right_true boot7_11_bp41_274)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_285_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2592513 5068800) 91 45 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_285 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2592513 5068800) 91 45 = true := boot7_11_bo_285_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_286_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2592513 5068800) 22 227 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_286 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2592513 5068800) 22 227 = true := boot7_11_bo_286_pl.down

theorem boot7_11_bc_287 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2592513 5068800) 113 45 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_285 boot7_11_bo_286

theorem boot7_11_bt_284 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2) 2592513 5068800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_287

theorem boot7_11_bh1_283 : (Nat.ble 220000000000 2592513 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2) 2592513 5068800) = true := or_right_true boot7_11_bt_284

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_288_pl : PLift (powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2)) 29 2592513 5068800 115200 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_288 : powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2)) 29 2592513 5068800 115200 = true := boot7_11_bh2_288_pl.down

theorem boot7_11_bp43_282 : powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (43+2)) 30 60291 115200 115200 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_283 boot7_11_bh2_288

theorem boot7_11_bo_281 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 1 43 = true := testOdd_one (or_right_true boot7_11_bp43_282)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_289_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 2 45 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_289 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 2 45 = true := boot7_11_bo_289_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_290_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 2 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_290 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 2 49 = true := boot7_11_bo_290_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_291_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 4 53 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_291 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 4 53 = true := boot7_11_bo_291_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_292_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 6 61 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_292 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 6 61 = true := boot7_11_bo_292_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_293_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 14 73 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_293 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 14 73 = true := boot7_11_bo_293_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_294_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 30 101 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_294 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 30 101 = true := boot7_11_bo_294_pl.down

theorem boot7_11_bc_295 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 3 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_255 boot7_11_bo_263

theorem boot7_11_bc_296 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 4 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_295 boot7_11_bo_264

theorem boot7_11_bc_297 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 5 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_296 boot7_11_bo_272

theorem boot7_11_bc_298 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 6 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_297 boot7_11_bo_273

theorem boot7_11_bc_299 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 7 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_298 boot7_11_bo_281

theorem boot7_11_bc_300 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 9 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_299 boot7_11_bo_289

theorem boot7_11_bc_301 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 11 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_300 boot7_11_bo_290

theorem boot7_11_bc_302 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 15 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_301 boot7_11_bo_291

theorem boot7_11_bc_303 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 21 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_302 boot7_11_bo_292

theorem boot7_11_bc_304 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 35 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_303 boot7_11_bo_293

theorem boot7_11_bc_305 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 60291 115200) 65 31 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_304 boot7_11_bo_294

theorem boot7_11_bt_254 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (29+2) 60291 115200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_305

theorem boot7_11_bh1_253 : (Nat.ble 220000000000 60291 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (29+2) 60291 115200) = true := or_right_true boot7_11_bt_254

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_306_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (29+2)) 29 60291 115200 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_306 : powLoop 29 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (29+2)) 29 60291 115200 3840 = true := boot7_11_bh2_306_pl.down

theorem boot7_11_bp29_252 : powLoop 29 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (29+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_253 boot7_11_bh2_306

theorem boot7_11_bo_251 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 29 = true := testOdd_one (or_right_true boot7_11_bp29_252)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_311_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_311 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 2 33 = true := boot7_11_bo_311_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_316_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2384613 4669440) 56 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_316 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2384613 4669440) 56 39 = true := boot7_11_bo_316_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_317_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2384613 4669440) 69 151 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_317 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2384613 4669440) 69 151 = true := boot7_11_bo_317_pl.down

theorem boot7_11_bc_318 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 5 2384613 4669440) 125 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_316 boot7_11_bo_317

theorem boot7_11_bt_315 : bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2) 2384613 4669440 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_318

theorem boot7_11_bh1_314 : (Nat.ble 220000000000 2384613 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2) 2384613 4669440) = true := or_right_true boot7_11_bt_315

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_319_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 29 2384613 4669440 122880 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_319 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 29 2384613 4669440 122880 = true := boot7_11_bh2_319_pl.down

theorem boot7_11_bp37_313 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (37+2)) 30 64449 122880 122880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_314 boot7_11_bh2_319

theorem boot7_11_bo_312 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 1 37 = true := testOdd_one (or_right_true boot7_11_bp37_313)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_320_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_320 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 1 39 = true := boot7_11_bo_320_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh1_323_pl : PLift ((Nat.ble 220000000000 2642409 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2) 2642409 5160960) = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh1_323 : (Nat.ble 220000000000 2642409 || bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2) 2642409 5160960) = true := boot7_11_bh1_323_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_324_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 29 2642409 5160960 122880 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_324 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 29 2642409 5160960 122880 = true := boot7_11_bh2_324_pl.down

theorem boot7_11_bp41_322 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 6 (41+2)) 30 64449 122880 122880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_323 boot7_11_bh2_324

theorem boot7_11_bo_321 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 1 41 = true := testOdd_one (or_right_true boot7_11_bp41_322)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_325_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 2 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_325 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 2 43 = true := boot7_11_bo_325_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_326_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 1 47 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_326 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 1 47 = true := boot7_11_bo_326_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_327_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 5 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_327 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 5 49 = true := boot7_11_bo_327_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_328_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 6 59 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_328 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 6 59 = true := boot7_11_bo_328_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_329_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 15 71 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_329 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 15 71 = true := boot7_11_bo_329_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_330_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 27 101 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_330 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 27 101 = true := boot7_11_bo_330_pl.down

theorem boot7_11_bc_331 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 3 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_311 boot7_11_bo_312

theorem boot7_11_bc_332 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 4 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_331 boot7_11_bo_320

theorem boot7_11_bc_333 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 5 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_332 boot7_11_bo_321

theorem boot7_11_bc_334 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 7 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_333 boot7_11_bo_325

theorem boot7_11_bc_335 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 8 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_334 boot7_11_bo_326

theorem boot7_11_bc_336 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 13 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_335 boot7_11_bo_327

theorem boot7_11_bc_337 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 19 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_336 boot7_11_bo_328

theorem boot7_11_bc_338 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 34 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_337 boot7_11_bo_329

theorem boot7_11_bc_339 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 64449 122880) 61 33 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_338 boot7_11_bo_330

theorem boot7_11_bt_310 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (31+2) 64449 122880 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_339

theorem boot7_11_bh1_309 : (Nat.ble 220000000000 64449 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (31+2) 64449 122880) = true := or_right_true boot7_11_bt_310

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_340_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (31+2)) 29 64449 122880 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_340 : powLoop 31 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (31+2)) 29 64449 122880 3840 = true := boot7_11_bh2_340_pl.down

theorem boot7_11_bp31_308 : powLoop 31 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (31+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_309 boot7_11_bh2_340

theorem boot7_11_bo_307 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 31 = true := testOdd_one (or_right_true boot7_11_bp31_308)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_341_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_341 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 33 = true := boot7_11_bo_341_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_346_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 2 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_346 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 2 39 = true := boot7_11_bo_346_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_347_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 3 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_347 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 3 43 = true := boot7_11_bo_347_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_348_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 6 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_348 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 6 49 = true := boot7_11_bo_348_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_349_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 21 61 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_349 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 21 61 = true := boot7_11_bo_349_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_350_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 19 103 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_350 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 19 103 = true := boot7_11_bo_350_pl.down

theorem boot7_11_bc_351 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 5 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_346 boot7_11_bo_347

theorem boot7_11_bc_352 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 11 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_351 boot7_11_bo_348

theorem boot7_11_bc_353 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 32 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_352 boot7_11_bo_349

theorem boot7_11_bc_354 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 76923 145920) 51 39 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_353 boot7_11_bo_350

theorem boot7_11_bt_345 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (37+2) 76923 145920 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_354

theorem boot7_11_bh1_344 : (Nat.ble 220000000000 76923 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (37+2) 76923 145920) = true := or_right_true boot7_11_bt_345

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_355_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (37+2)) 29 76923 145920 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_355 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (37+2)) 29 76923 145920 3840 = true := boot7_11_bh2_355_pl.down

theorem boot7_11_bp37_343 : powLoop 37 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (37+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_344 boot7_11_bh2_355

theorem boot7_11_bo_342 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 37 = true := testOdd_one (or_right_true boot7_11_bp37_343)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_356_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_356 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 39 = true := boot7_11_bo_356_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_361_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 5 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_361 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 5 43 = true := boot7_11_bo_361_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_362_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 13 53 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_362 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 13 53 = true := boot7_11_bo_362_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_363_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 27 79 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_363 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 27 79 = true := boot7_11_bo_363_pl.down

theorem boot7_11_bc_364 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 18 43 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_361 boot7_11_bo_362

theorem boot7_11_bc_365 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 85239 161280) 45 43 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_364 boot7_11_bo_363

theorem boot7_11_bt_360 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (41+2) 85239 161280 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_365

theorem boot7_11_bh1_359 : (Nat.ble 220000000000 85239 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (41+2) 85239 161280) = true := or_right_true boot7_11_bt_360

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_366_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (41+2)) 29 85239 161280 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_366 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (41+2)) 29 85239 161280 3840 = true := boot7_11_bh2_366_pl.down

theorem boot7_11_bp41_358 : powLoop 41 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (41+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_359 boot7_11_bh2_366

theorem boot7_11_bo_357 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 41 = true := testOdd_one (or_right_true boot7_11_bp41_358)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_371_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 89397 168960) 8 45 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_371 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 89397 168960) 8 45 = true := boot7_11_bo_371_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_372_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 89397 168960) 36 61 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_372 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 89397 168960) 36 61 = true := boot7_11_bo_372_pl.down

theorem boot7_11_bc_373 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 89397 168960) 44 45 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_371 boot7_11_bo_372

theorem boot7_11_bt_370 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (43+2) 89397 168960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_373

theorem boot7_11_bh1_369 : (Nat.ble 220000000000 89397 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (43+2) 89397 168960) = true := or_right_true boot7_11_bt_370

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_374_pl : PLift (powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (43+2)) 29 89397 168960 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_374 : powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (43+2)) 29 89397 168960 3840 = true := boot7_11_bh2_374_pl.down

theorem boot7_11_bp43_368 : powLoop 43 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (43+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_369 boot7_11_bh2_374

theorem boot7_11_bo_367 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 43 = true := testOdd_one (or_right_true boot7_11_bp43_368)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_375_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 45 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_375 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 45 = true := boot7_11_bo_375_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_380_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 97713 184320) 15 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_380 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 97713 184320) 15 49 = true := boot7_11_bo_380_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_381_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 97713 184320) 24 79 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_381 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 97713 184320) 24 79 = true := boot7_11_bo_381_pl.down

theorem boot7_11_bc_382 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 97713 184320) 39 49 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_380 boot7_11_bo_381

theorem boot7_11_bt_379 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (47+2) 97713 184320 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_382

theorem boot7_11_bh1_378 : (Nat.ble 220000000000 97713 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (47+2) 97713 184320) = true := or_right_true boot7_11_bt_379

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_383_pl : PLift (powLoop 47 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (47+2)) 29 97713 184320 3840 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_383 : powLoop 47 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (47+2)) 29 97713 184320 3840 = true := boot7_11_bh2_383_pl.down

theorem boot7_11_bp47_377 : powLoop 47 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (47+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_378 boot7_11_bh2_383

theorem boot7_11_bo_376 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 1 47 = true := testOdd_one (or_right_true boot7_11_bp47_377)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_384_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 49 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_384 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 49 = true := boot7_11_bo_384_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_385_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 3 53 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_385 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 3 53 = true := boot7_11_bo_385_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_386_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 4 59 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_386 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 4 59 = true := boot7_11_bo_386_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_387_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 8 67 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_387 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 8 67 = true := boot7_11_bo_387_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_388_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 15 83 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_388 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 15 83 = true := boot7_11_bo_388_pl.down

theorem boot7_11_bc_389 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 2 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_4 boot7_11_bo_26

theorem boot7_11_bc_390 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 3 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_389 boot7_11_bo_27

theorem boot7_11_bc_391 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 4 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_390 boot7_11_bo_69

theorem boot7_11_bc_392 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 5 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_391 boot7_11_bo_163

theorem boot7_11_bc_393 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 6 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_392 boot7_11_bo_164

theorem boot7_11_bc_394 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 8 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_393 boot7_11_bo_250

theorem boot7_11_bc_395 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 9 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_394 boot7_11_bo_251

theorem boot7_11_bc_396 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 10 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_395 boot7_11_bo_307

theorem boot7_11_bc_397 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 12 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_396 boot7_11_bo_341

theorem boot7_11_bc_398 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 13 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_397 boot7_11_bo_342

theorem boot7_11_bc_399 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 14 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_398 boot7_11_bo_356

theorem boot7_11_bc_400 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 15 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_399 boot7_11_bo_357

theorem boot7_11_bc_401 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 16 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_400 boot7_11_bo_367

theorem boot7_11_bc_402 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 17 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_401 boot7_11_bo_375

theorem boot7_11_bc_403 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 18 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_402 boot7_11_bo_376

theorem boot7_11_bc_404 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 20 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_403 boot7_11_bo_384

theorem boot7_11_bc_405 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 23 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_404 boot7_11_bo_385

theorem boot7_11_bc_406 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 27 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_405 boot7_11_bo_386

theorem boot7_11_bc_407 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 35 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_406 boot7_11_bo_387

theorem boot7_11_bc_408 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 2079 3840) 50 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_407 boot7_11_bo_388

theorem boot7_11_b8_3 : bootstrap (caseMinM case7_11) (caseMult case7_11) 8 (case7_11.q+2) 2079 3840 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_408

theorem boot7_11_BL1h1_2 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2079 || (bootBody case7_11) 2079 3840) = true := or_right_true boot7_11_b8_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_412_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 2 13 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_412 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 2 13 = true := boot7_11_bo_412_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_417_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 29 19 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_417 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 29 19 = true := boot7_11_bo_417_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_418_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 43 77 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_418 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 43 77 = true := boot7_11_bo_418_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_419_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 123 163 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_419 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 123 163 = true := boot7_11_bo_419_pl.down

theorem boot7_11_bc_420 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 72 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_417 boot7_11_bo_418

theorem boot7_11_bc_421 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 388773 766080) 195 19 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_420 boot7_11_bo_419

theorem boot7_11_bt_416 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2) 388773 766080 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_421

theorem boot7_11_bh1_415 : (Nat.ble 220000000000 388773 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2) 388773 766080) = true := or_right_true boot7_11_bt_416

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_422_pl : PLift (powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 29 388773 766080 42560 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_422 : powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 29 388773 766080 42560 = true := boot7_11_bh2_422_pl.down

theorem boot7_11_bp17_414 : powLoop 17 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (17+2)) 30 22869 42560 42560 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_415 boot7_11_bh2_422

theorem boot7_11_bo_413 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 1 17 = true := testOdd_one (or_right_true boot7_11_bp17_414)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_427_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 434511 851200) 35 21 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_427 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 434511 851200) 35 21 = true := boot7_11_bo_427_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_428_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 434511 851200) 102 91 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_428 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 434511 851200) 102 91 = true := boot7_11_bo_428_pl.down

theorem boot7_11_bc_429 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 6 434511 851200) 137 21 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_427 boot7_11_bo_428

theorem boot7_11_bt_426 : bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2) 434511 851200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_429

theorem boot7_11_bh1_425 : (Nat.ble 220000000000 434511 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2) 434511 851200) = true := or_right_true boot7_11_bt_426

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_430_pl : PLift (powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 29 434511 851200 42560 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_430 : powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 29 434511 851200 42560 = true := boot7_11_bh2_430_pl.down

theorem boot7_11_bp19_424 : powLoop 19 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (19+2)) 30 22869 42560 42560 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_425 boot7_11_bh2_430

theorem boot7_11_bo_423 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 1 19 = true := testOdd_one (or_right_true boot7_11_bp19_424)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_431_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_431 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 1 21 = true := boot7_11_bo_431_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh1_434_pl : PLift ((Nat.ble 220000000000 525987 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2) 525987 1021440) = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh1_434 : (Nat.ble 220000000000 525987 || bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2) 525987 1021440) = true := boot7_11_bh1_434_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bh2_435_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 29 525987 1021440 42560 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bh2_435 : powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 29 525987 1021440 42560 = true := boot7_11_bh2_435_pl.down

theorem boot7_11_bp23_433 : powLoop 23 220000000000 (bootstrap (caseMinM case7_11) (caseMult case7_11) 7 (23+2)) 30 22869 42560 42560 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_bh1_434 boot7_11_bh2_435

theorem boot7_11_bo_432 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 1 23 = true := testOdd_one (or_right_true boot7_11_bp23_433)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_436_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_436 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 25 = true := boot7_11_bo_436_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_437_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_437 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 31 = true := boot7_11_bo_437_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_438_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 37 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_438 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 37 = true := boot7_11_bo_438_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_439_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 12 43 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_439 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 12 43 = true := boot7_11_bo_439_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_440_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 27 67 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_440 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 27 67 = true := boot7_11_bo_440_pl.down

theorem boot7_11_bc_441 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 3 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_412 boot7_11_bo_413

theorem boot7_11_bc_442 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 4 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_441 boot7_11_bo_423

theorem boot7_11_bc_443 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 5 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_442 boot7_11_bo_431

theorem boot7_11_bc_444 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 6 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_443 boot7_11_bo_432

theorem boot7_11_bc_445 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 9 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_444 boot7_11_bo_436

theorem boot7_11_bc_446 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 12 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_445 boot7_11_bo_437

theorem boot7_11_bc_447 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 15 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_446 boot7_11_bo_438

theorem boot7_11_bc_448 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 27 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_447 boot7_11_bo_439

theorem boot7_11_bc_449 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 22869 42560) 54 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_448 boot7_11_bo_440

theorem boot7_11_b8_411 : bootstrap (caseMinM case7_11) (caseMult case7_11) 8 (case7_11.q+2) 22869 42560 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_449

theorem boot7_11_BL1h1_410 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (bootBody case7_11) 22869 42560) = true := or_right_true boot7_11_b8_411

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_453_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 3 13 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_453 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 3 13 = true := boot7_11_bo_453_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_454_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 2 19 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_454 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 2 19 = true := boot7_11_bo_454_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_455_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 3 23 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_455 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 3 23 = true := boot7_11_bo_455_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_456_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 6 29 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_456 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 6 29 = true := boot7_11_bo_456_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_bo_457_pl : PLift (testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 32 41 = true) := ⟨by decide +kernel⟩
theorem boot7_11_bo_457 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 32 41 = true := boot7_11_bo_457_pl.down

theorem boot7_11_bc_458 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 5 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bo_453 boot7_11_bo_454

theorem boot7_11_bc_459 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 8 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_458 boot7_11_bo_455

theorem boot7_11_bc_460 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 14 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_459 boot7_11_bo_456

theorem boot7_11_bc_461 : testOdd (bootStepPred (caseMinM case7_11) (caseMult case7_11) 7 251559 468480) 46 13 = true := testOdd_split_eq (by decide) (by decide) boot7_11_bc_460 boot7_11_bo_457

theorem boot7_11_b8_452 : bootstrap (caseMinM case7_11) (caseMult case7_11) 8 (case7_11.q+2) 251559 468480 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_11_bc_461

theorem boot7_11_BL1h1_451 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 251559 || (bootBody case7_11) 251559 468480) = true := or_right_true boot7_11_b8_452

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_11_BL1h2_462_pl : PLift (powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (bootBody case7_11) 27 251559 468480 320 = true) := ⟨by decide +kernel⟩
theorem boot7_11_BL1h2_462 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (bootBody case7_11) 27 251559 468480 320 = true := boot7_11_BL1h2_462_pl.down

theorem boot7_11_BL1h2_450 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (bootBody case7_11) 28 22869 42560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_BL1h1_451 boot7_11_BL1h2_462

theorem boot7_11_BL1h2_409 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (bootBody case7_11) 29 2079 3840 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_BL1h1_410 boot7_11_BL1h2_450

theorem boot7_11_btop_1 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (bootBody case7_11) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_11_BL1h1_2 boot7_11_BL1h2_409

theorem boot7_11 : scanBoot case7_11 = true := boot7_11_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_GL1h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2079 || (gapBody case7_11 2) 2079 3840) = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_GL1h1_2 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2079 || (gapBody case7_11 2) 2079 3840) = true := gap7_11_2_GL1h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (gapBody case7_11 2) 22869 42560) = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (gapBody case7_11 2) 22869 42560) = true := gap7_11_2_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_GL1h1_6_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 251559 || (gapBody case7_11 2) 251559 468480) = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_GL1h1_6 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 251559 || (gapBody case7_11 2) 251559 468480) = true := gap7_11_2_GL1h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_wo_10_pl : PLift (testOdd (walkStepPred 2 11 2 2767149 5153600) 2 15 = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_wo_10 : testOdd (walkStepPred 2 11 2 2767149 5153600) 2 15 = true := gap7_11_2_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_wo_11_pl : PLift (testOdd (walkStepPred 2 11 2 2767149 5153600) 6 19 = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_wo_11 : testOdd (walkStepPred 2 11 2 2767149 5153600) 6 19 = true := gap7_11_2_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_wo_12_pl : PLift (testOdd (walkStepPred 2 11 2 2767149 5153600) 15 31 = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_wo_12 : testOdd (walkStepPred 2 11 2 2767149 5153600) 15 31 = true := gap7_11_2_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_wo_13_pl : PLift (testOdd (walkStepPred 2 11 2 2767149 5153600) 22 61 = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_wo_13 : testOdd (walkStepPred 2 11 2 2767149 5153600) 22 61 = true := gap7_11_2_wo_13_pl.down

theorem gap7_11_2_wc_14 : testOdd (walkStepPred 2 11 2 2767149 5153600) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_2_wo_10 gap7_11_2_wo_11

theorem gap7_11_2_wc_15 : testOdd (walkStepPred 2 11 2 2767149 5153600) 23 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_2_wc_14 gap7_11_2_wo_12

theorem gap7_11_2_wc_16 : testOdd (walkStepPred 2 11 2 2767149 5153600) 45 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_2_wc_15 gap7_11_2_wo_13

theorem gap7_11_2_w12_9 : walk 2 12 2 (case7_11.q+2) 2767149 5153600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_2_wc_16

theorem gap7_11_2_GL1h1_8 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2767149 || (gapBody case7_11 2) 2767149 5153600) = true := or_right_true (or_right_true gap7_11_2_w12_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_2_GL1h2_17_pl : PLift (powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 2) 26 2767149 5153600 320 = true) := ⟨by decide +kernel⟩
theorem gap7_11_2_GL1h2_17 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 2) 26 2767149 5153600 320 = true := gap7_11_2_GL1h2_17_pl.down

theorem gap7_11_2_GL1h2_7 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 2) 27 251559 468480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_2_GL1h1_8 gap7_11_2_GL1h2_17

theorem gap7_11_2_GL1h2_5 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 2) 28 22869 42560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_2_GL1h1_6 gap7_11_2_GL1h2_7

theorem gap7_11_2_GL1h2_3 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 2) 29 2079 3840 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_2_GL1h1_4 gap7_11_2_GL1h2_5

theorem gap7_11_2_gtop_1 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 2) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_2_GL1h1_2 gap7_11_2_GL1h2_3

theorem gap7_11_2 : scanGap case7_11 2 = true := gap7_11_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_5_gtop_1_pl : PLift (powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 5) 30 189 320 320 = true) := ⟨by decide +kernel⟩
theorem gap7_11_5_gtop_1 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 5) 30 189 320 320 = true := gap7_11_5_gtop_1_pl.down

theorem gap7_11_5 : scanGap case7_11 5 = true := gap7_11_5_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_4_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 2 13 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_4 : testOdd (walkStepPred 6 11 2 2079 3840) 2 13 = true := gap7_11_6_wo_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_7_pl : PLift ((Nat.ble ((10^21-1)/17+1) 35343 || walk 6 11 1 (17+2) 35343 69120) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_7 : (Nat.ble ((10^21-1)/17+1) 35343 || walk 6 11 1 (17+2) 35343 69120) = true := gap7_11_6_wh1_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_11_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 4 53 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_11 : testOdd (walkStepPred 6 10 1 600831 1178880) 4 53 = true := gap7_11_6_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_16_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 31 347 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_16 : testOdd (walkStepPred 6 9 0 36650691 73090560) 31 347 = true := gap7_11_6_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_17_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 27 409 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_17 : testOdd (walkStepPred 6 9 0 36650691 73090560) 27 409 = true := gap7_11_6_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_18_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 39 463 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_18 : testOdd (walkStepPred 6 9 0 36650691 73090560) 39 463 = true := gap7_11_6_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_19_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 39 541 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_19 : testOdd (walkStepPred 6 9 0 36650691 73090560) 39 541 = true := gap7_11_6_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_20_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 45 619 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_20 : testOdd (walkStepPred 6 9 0 36650691 73090560) 45 619 = true := gap7_11_6_wo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_21_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 75 709 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_21 : testOdd (walkStepPred 6 9 0 36650691 73090560) 75 709 = true := gap7_11_6_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_22_pl : PLift (testOdd (walkStepPred 6 9 0 36650691 73090560) 267 859 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_22 : testOdd (walkStepPred 6 9 0 36650691 73090560) 267 859 = true := gap7_11_6_wo_22_pl.down

theorem gap7_11_6_wc_23 : testOdd (walkStepPred 6 9 0 36650691 73090560) 58 347 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_16 gap7_11_6_wo_17

theorem gap7_11_6_wc_24 : testOdd (walkStepPred 6 9 0 36650691 73090560) 97 347 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_23 gap7_11_6_wo_18

theorem gap7_11_6_wc_25 : testOdd (walkStepPred 6 9 0 36650691 73090560) 136 347 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_24 gap7_11_6_wo_19

theorem gap7_11_6_wc_26 : testOdd (walkStepPred 6 9 0 36650691 73090560) 181 347 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_25 gap7_11_6_wo_20

theorem gap7_11_6_wc_27 : testOdd (walkStepPred 6 9 0 36650691 73090560) 256 347 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_26 gap7_11_6_wo_21

theorem gap7_11_6_wc_28 : testOdd (walkStepPred 6 9 0 36650691 73090560) 523 347 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_27 gap7_11_6_wo_22

theorem gap7_11_6_wk_15 : walk 6 10 0 (61+2) 36650691 73090560 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_28

theorem gap7_11_6_wh1_14 : (Nat.ble ((10^21-1)/61+1) 36650691 || walk 6 10 0 (61+2) 36650691 73090560) = true := or_right_true gap7_11_6_wk_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_29_pl : PLift (powLoop 61 ((10^21-1)/61+1) (walk 6 10 0 (61+2)) 29 36650691 73090560 1178880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_29 : powLoop 61 ((10^21-1)/61+1) (walk 6 10 0 (61+2)) 29 36650691 73090560 1178880 = true := gap7_11_6_wh2_29_pl.down

theorem gap7_11_6_wp61_13 : powLoop 61 ((10^21-1)/61+1) (walk 6 10 0 (61+2)) 30 600831 1178880 1178880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_14 gap7_11_6_wh2_29

theorem gap7_11_6_wo_12 : testOdd (walkStepPred 6 10 1 600831 1178880) 1 61 = true := testOdd_one (or_right_true gap7_11_6_wp61_13)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_30_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 5 63 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_30 : testOdd (walkStepPred 6 10 1 600831 1178880) 5 63 = true := gap7_11_6_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_35_pl : PLift (testOdd (walkStepPred 6 9 0 43860663 87237120) 24 181 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_35 : testOdd (walkStepPred 6 9 0 43860663 87237120) 24 181 = true := gap7_11_6_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_36_pl : PLift (testOdd (walkStepPred 6 9 0 43860663 87237120) 72 229 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_36 : testOdd (walkStepPred 6 9 0 43860663 87237120) 72 229 = true := gap7_11_6_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_37_pl : PLift (testOdd (walkStepPred 6 9 0 43860663 87237120) 178 373 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_37 : testOdd (walkStepPred 6 9 0 43860663 87237120) 178 373 = true := gap7_11_6_wo_37_pl.down

theorem gap7_11_6_wc_38 : testOdd (walkStepPred 6 9 0 43860663 87237120) 96 181 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_35 gap7_11_6_wo_36

theorem gap7_11_6_wc_39 : testOdd (walkStepPred 6 9 0 43860663 87237120) 274 181 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_38 gap7_11_6_wo_37

theorem gap7_11_6_wk_34 : walk 6 10 0 (73+2) 43860663 87237120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_39

theorem gap7_11_6_wh1_33 : (Nat.ble ((10^21-1)/73+1) 43860663 || walk 6 10 0 (73+2) 43860663 87237120) = true := or_right_true gap7_11_6_wk_34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_40_pl : PLift (powLoop 73 ((10^21-1)/73+1) (walk 6 10 0 (73+2)) 29 43860663 87237120 1178880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_40 : powLoop 73 ((10^21-1)/73+1) (walk 6 10 0 (73+2)) 29 43860663 87237120 1178880 = true := gap7_11_6_wh2_40_pl.down

theorem gap7_11_6_wp73_32 : powLoop 73 ((10^21-1)/73+1) (walk 6 10 0 (73+2)) 30 600831 1178880 1178880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_33 gap7_11_6_wh2_40

theorem gap7_11_6_wo_31 : testOdd (walkStepPred 6 10 1 600831 1178880) 1 73 = true := testOdd_one (or_right_true gap7_11_6_wp73_32)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_41_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 2 75 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_41 : testOdd (walkStepPred 6 10 1 600831 1178880) 2 75 = true := gap7_11_6_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_46_pl : PLift (testOdd (walkStepPred 6 9 0 47465649 94310400) 38 153 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_46 : testOdd (walkStepPred 6 9 0 47465649 94310400) 38 153 = true := gap7_11_6_wo_46_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_47_pl : PLift (testOdd (walkStepPred 6 9 0 47465649 94310400) 114 229 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_47 : testOdd (walkStepPred 6 9 0 47465649 94310400) 114 229 = true := gap7_11_6_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_48_pl : PLift (testOdd (walkStepPred 6 9 0 47465649 94310400) 78 457 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_48 : testOdd (walkStepPred 6 9 0 47465649 94310400) 78 457 = true := gap7_11_6_wo_48_pl.down

theorem gap7_11_6_wc_49 : testOdd (walkStepPred 6 9 0 47465649 94310400) 152 153 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_46 gap7_11_6_wo_47

theorem gap7_11_6_wc_50 : testOdd (walkStepPred 6 9 0 47465649 94310400) 230 153 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_49 gap7_11_6_wo_48

theorem gap7_11_6_wk_45 : walk 6 10 0 (79+2) 47465649 94310400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_50

theorem gap7_11_6_wh1_44 : (Nat.ble ((10^21-1)/79+1) 47465649 || walk 6 10 0 (79+2) 47465649 94310400) = true := or_right_true gap7_11_6_wk_45

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_51_pl : PLift (powLoop 79 ((10^21-1)/79+1) (walk 6 10 0 (79+2)) 29 47465649 94310400 1178880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_51 : powLoop 79 ((10^21-1)/79+1) (walk 6 10 0 (79+2)) 29 47465649 94310400 1178880 = true := gap7_11_6_wh2_51_pl.down

theorem gap7_11_6_wp79_43 : powLoop 79 ((10^21-1)/79+1) (walk 6 10 0 (79+2)) 30 600831 1178880 1178880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_44 gap7_11_6_wh2_51

theorem gap7_11_6_wo_42 : testOdd (walkStepPred 6 10 1 600831 1178880) 1 79 = true := testOdd_one (or_right_true gap7_11_6_wp79_43)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_52_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 5 81 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_52 : testOdd (walkStepPred 6 10 1 600831 1178880) 5 81 = true := gap7_11_6_wo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_57_pl : PLift (testOdd (walkStepPred 6 9 0 54675621 108456960) 44 123 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_57 : testOdd (walkStepPred 6 9 0 54675621 108456960) 44 123 = true := gap7_11_6_wo_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_58_pl : PLift (testOdd (walkStepPred 6 9 0 54675621 108456960) 141 211 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_58 : testOdd (walkStepPred 6 9 0 54675621 108456960) 141 211 = true := gap7_11_6_wo_58_pl.down

theorem gap7_11_6_wc_59 : testOdd (walkStepPred 6 9 0 54675621 108456960) 185 123 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_57 gap7_11_6_wo_58

theorem gap7_11_6_wk_56 : walk 6 10 0 (91+2) 54675621 108456960 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_59

theorem gap7_11_6_wh1_55 : (Nat.ble ((10^21-1)/91+1) 54675621 || walk 6 10 0 (91+2) 54675621 108456960) = true := or_right_true gap7_11_6_wk_56

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_60_pl : PLift (powLoop 91 ((10^21-1)/91+1) (walk 6 10 0 (91+2)) 29 54675621 108456960 1178880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_60 : powLoop 91 ((10^21-1)/91+1) (walk 6 10 0 (91+2)) 29 54675621 108456960 1178880 = true := gap7_11_6_wh2_60_pl.down

theorem gap7_11_6_wp91_54 : powLoop 91 ((10^21-1)/91+1) (walk 6 10 0 (91+2)) 30 600831 1178880 1178880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_55 gap7_11_6_wh2_60

theorem gap7_11_6_wo_53 : testOdd (walkStepPred 6 10 1 600831 1178880) 1 91 = true := testOdd_one (or_right_true gap7_11_6_wp91_54)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_61_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 5 93 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_61 : testOdd (walkStepPred 6 10 1 600831 1178880) 5 93 = true := gap7_11_6_wo_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_66_pl : PLift (testOdd (walkStepPred 6 9 0 61885593 122603520) 89 105 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_66 : testOdd (walkStepPred 6 9 0 61885593 122603520) 89 105 = true := gap7_11_6_wo_66_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_67_pl : PLift (testOdd (walkStepPred 6 9 0 61885593 122603520) 124 283 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_67 : testOdd (walkStepPred 6 9 0 61885593 122603520) 124 283 = true := gap7_11_6_wo_67_pl.down

theorem gap7_11_6_wc_68 : testOdd (walkStepPred 6 9 0 61885593 122603520) 213 105 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_66 gap7_11_6_wo_67

theorem gap7_11_6_wk_65 : walk 6 10 0 (103+2) 61885593 122603520 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_68

theorem gap7_11_6_wh1_64 : (Nat.ble ((10^21-1)/103+1) 61885593 || walk 6 10 0 (103+2) 61885593 122603520) = true := or_right_true gap7_11_6_wk_65

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_69_pl : PLift (powLoop 103 ((10^21-1)/103+1) (walk 6 10 0 (103+2)) 29 61885593 122603520 1178880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_69 : powLoop 103 ((10^21-1)/103+1) (walk 6 10 0 (103+2)) 29 61885593 122603520 1178880 = true := gap7_11_6_wh2_69_pl.down

theorem gap7_11_6_wp103_63 : powLoop 103 ((10^21-1)/103+1) (walk 6 10 0 (103+2)) 30 600831 1178880 1178880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_64 gap7_11_6_wh2_69

theorem gap7_11_6_wo_62 : testOdd (walkStepPred 6 10 1 600831 1178880) 1 103 = true := testOdd_one (or_right_true gap7_11_6_wp103_63)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_70_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 11 105 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_70 : testOdd (walkStepPred 6 10 1 600831 1178880) 11 105 = true := gap7_11_6_wo_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_71_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 6 127 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_71 : testOdd (walkStepPred 6 10 1 600831 1178880) 6 127 = true := gap7_11_6_wo_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_72_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 9 139 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_72 : testOdd (walkStepPred 6 10 1 600831 1178880) 9 139 = true := gap7_11_6_wo_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_73_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 8 157 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_73 : testOdd (walkStepPred 6 10 1 600831 1178880) 8 157 = true := gap7_11_6_wo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_74_pl : PLift (testOdd (walkStepPred 6 10 1 600831 1178880) 73 173 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_74 : testOdd (walkStepPred 6 10 1 600831 1178880) 73 173 = true := gap7_11_6_wo_74_pl.down

theorem gap7_11_6_wc_75 : testOdd (walkStepPred 6 10 1 600831 1178880) 5 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_11 gap7_11_6_wo_12

theorem gap7_11_6_wc_76 : testOdd (walkStepPred 6 10 1 600831 1178880) 10 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_75 gap7_11_6_wo_30

theorem gap7_11_6_wc_77 : testOdd (walkStepPred 6 10 1 600831 1178880) 11 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_76 gap7_11_6_wo_31

theorem gap7_11_6_wc_78 : testOdd (walkStepPred 6 10 1 600831 1178880) 13 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_77 gap7_11_6_wo_41

theorem gap7_11_6_wc_79 : testOdd (walkStepPred 6 10 1 600831 1178880) 14 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_78 gap7_11_6_wo_42

theorem gap7_11_6_wc_80 : testOdd (walkStepPred 6 10 1 600831 1178880) 19 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_79 gap7_11_6_wo_52

theorem gap7_11_6_wc_81 : testOdd (walkStepPred 6 10 1 600831 1178880) 20 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_80 gap7_11_6_wo_53

theorem gap7_11_6_wc_82 : testOdd (walkStepPred 6 10 1 600831 1178880) 25 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_81 gap7_11_6_wo_61

theorem gap7_11_6_wc_83 : testOdd (walkStepPred 6 10 1 600831 1178880) 26 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_82 gap7_11_6_wo_62

theorem gap7_11_6_wc_84 : testOdd (walkStepPred 6 10 1 600831 1178880) 37 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_83 gap7_11_6_wo_70

theorem gap7_11_6_wc_85 : testOdd (walkStepPred 6 10 1 600831 1178880) 43 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_84 gap7_11_6_wo_71

theorem gap7_11_6_wc_86 : testOdd (walkStepPred 6 10 1 600831 1178880) 52 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_85 gap7_11_6_wo_72

theorem gap7_11_6_wc_87 : testOdd (walkStepPred 6 10 1 600831 1178880) 60 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_86 gap7_11_6_wo_73

theorem gap7_11_6_wc_88 : testOdd (walkStepPred 6 10 1 600831 1178880) 133 53 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_87 gap7_11_6_wo_74

theorem gap7_11_6_wk_10 : walk 6 11 1 (17+2) 600831 1178880 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_88

theorem gap7_11_6_wh1_9 : (Nat.ble ((10^21-1)/17+1) 600831 || walk 6 11 1 (17+2) 600831 1178880) = true := or_right_true gap7_11_6_wk_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_89_pl : PLift (powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 28 600831 1178880 3840 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_89 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 28 600831 1178880 3840 = true := gap7_11_6_wh2_89_pl.down

theorem gap7_11_6_wh2_8 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 29 35343 69120 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_9 gap7_11_6_wh2_89

theorem gap7_11_6_wp17_6 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_7 gap7_11_6_wh2_8

theorem gap7_11_6_wo_5 : testOdd (walkStepPred 6 11 2 2079 3840) 1 17 = true := testOdd_one (or_right_true gap7_11_6_wp17_6)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_94_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 3 35 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_94 : testOdd (walkStepPred 6 10 1 39501 76800) 3 35 = true := gap7_11_6_wo_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_97_pl : PLift ((Nat.ble ((10^21-1)/41+1) 1619541 || walk 6 10 0 (41+2) 1619541 3225600) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_97 : (Nat.ble ((10^21-1)/41+1) 1619541 || walk 6 10 0 (41+2) 1619541 3225600) = true := gap7_11_6_wh1_97_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_101_pl : PLift (testOdd (walkStepPred 6 9 0 66401181 132326400) 17 279 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_101 : testOdd (walkStepPred 6 9 0 66401181 132326400) 17 279 = true := gap7_11_6_wo_101_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_102_pl : PLift (testOdd (walkStepPred 6 9 0 66401181 132326400) 27 313 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_102 : testOdd (walkStepPred 6 9 0 66401181 132326400) 27 313 = true := gap7_11_6_wo_102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_103_pl : PLift (testOdd (walkStepPred 6 9 0 66401181 132326400) 48 367 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_103 : testOdd (walkStepPred 6 9 0 66401181 132326400) 48 367 = true := gap7_11_6_wo_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_104_pl : PLift (testOdd (walkStepPred 6 9 0 66401181 132326400) 84 463 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_104 : testOdd (walkStepPred 6 9 0 66401181 132326400) 84 463 = true := gap7_11_6_wo_104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_105_pl : PLift (testOdd (walkStepPred 6 9 0 66401181 132326400) 245 631 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_105 : testOdd (walkStepPred 6 9 0 66401181 132326400) 245 631 = true := gap7_11_6_wo_105_pl.down

theorem gap7_11_6_wc_106 : testOdd (walkStepPred 6 9 0 66401181 132326400) 44 279 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_101 gap7_11_6_wo_102

theorem gap7_11_6_wc_107 : testOdd (walkStepPred 6 9 0 66401181 132326400) 92 279 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_106 gap7_11_6_wo_103

theorem gap7_11_6_wc_108 : testOdd (walkStepPred 6 9 0 66401181 132326400) 176 279 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_107 gap7_11_6_wo_104

theorem gap7_11_6_wc_109 : testOdd (walkStepPred 6 9 0 66401181 132326400) 421 279 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_108 gap7_11_6_wo_105

theorem gap7_11_6_wk_100 : walk 6 10 0 (41+2) 66401181 132326400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_109

theorem gap7_11_6_wh1_99 : (Nat.ble ((10^21-1)/41+1) 66401181 || walk 6 10 0 (41+2) 66401181 132326400) = true := or_right_true gap7_11_6_wk_100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_110_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 6 10 0 (41+2)) 28 66401181 132326400 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_110 : powLoop 41 ((10^21-1)/41+1) (walk 6 10 0 (41+2)) 28 66401181 132326400 76800 = true := gap7_11_6_wh2_110_pl.down

theorem gap7_11_6_wh2_98 : powLoop 41 ((10^21-1)/41+1) (walk 6 10 0 (41+2)) 29 1619541 3225600 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_99 gap7_11_6_wh2_110

theorem gap7_11_6_wp41_96 : powLoop 41 ((10^21-1)/41+1) (walk 6 10 0 (41+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_97 gap7_11_6_wh2_98

theorem gap7_11_6_wo_95 : testOdd (walkStepPred 6 10 1 39501 76800) 1 41 = true := testOdd_one (or_right_true gap7_11_6_wp41_96)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_111_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_111 : testOdd (walkStepPred 6 10 1 39501 76800) 2 43 = true := gap7_11_6_wo_111_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_114_pl : PLift ((Nat.ble ((10^21-1)/47+1) 1856547 || walk 6 10 0 (47+2) 1856547 3686400) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_114 : (Nat.ble ((10^21-1)/47+1) 1856547 || walk 6 10 0 (47+2) 1856547 3686400) = true := gap7_11_6_wh1_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_118_pl : PLift (testOdd (walkStepPred 6 9 0 87257709 173337600) 31 149 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_118 : testOdd (walkStepPred 6 9 0 87257709 173337600) 31 149 = true := gap7_11_6_wo_118_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_119_pl : PLift (testOdd (walkStepPred 6 9 0 87257709 173337600) 193 211 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_119 : testOdd (walkStepPred 6 9 0 87257709 173337600) 193 211 = true := gap7_11_6_wo_119_pl.down

theorem gap7_11_6_wc_120 : testOdd (walkStepPred 6 9 0 87257709 173337600) 224 149 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_118 gap7_11_6_wo_119

theorem gap7_11_6_wk_117 : walk 6 10 0 (47+2) 87257709 173337600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_120

theorem gap7_11_6_wh1_116 : (Nat.ble ((10^21-1)/47+1) 87257709 || walk 6 10 0 (47+2) 87257709 173337600) = true := or_right_true gap7_11_6_wk_117

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_121_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 6 10 0 (47+2)) 28 87257709 173337600 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_121 : powLoop 47 ((10^21-1)/47+1) (walk 6 10 0 (47+2)) 28 87257709 173337600 76800 = true := gap7_11_6_wh2_121_pl.down

theorem gap7_11_6_wh2_115 : powLoop 47 ((10^21-1)/47+1) (walk 6 10 0 (47+2)) 29 1856547 3686400 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_116 gap7_11_6_wh2_121

theorem gap7_11_6_wp47_113 : powLoop 47 ((10^21-1)/47+1) (walk 6 10 0 (47+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_114 gap7_11_6_wh2_115

theorem gap7_11_6_wo_112 : testOdd (walkStepPred 6 10 1 39501 76800) 1 47 = true := testOdd_one (or_right_true gap7_11_6_wp47_113)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_126_pl : PLift (testOdd (walkStepPred 6 9 0 1935549 3840000) 3 125 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_126 : testOdd (walkStepPred 6 9 0 1935549 3840000) 3 125 = true := gap7_11_6_wo_126_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_127_pl : PLift (testOdd (walkStepPred 6 9 0 1935549 3840000) 34 131 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_127 : testOdd (walkStepPred 6 9 0 1935549 3840000) 34 131 = true := gap7_11_6_wo_127_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_128_pl : PLift (testOdd (walkStepPred 6 9 0 1935549 3840000) 36 199 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_128 : testOdd (walkStepPred 6 9 0 1935549 3840000) 36 199 = true := gap7_11_6_wo_128_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_129_pl : PLift (testOdd (walkStepPred 6 9 0 1935549 3840000) 33 271 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_129 : testOdd (walkStepPred 6 9 0 1935549 3840000) 33 271 = true := gap7_11_6_wo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_130_pl : PLift (testOdd (walkStepPred 6 9 0 1935549 3840000) 144 337 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_130 : testOdd (walkStepPred 6 9 0 1935549 3840000) 144 337 = true := gap7_11_6_wo_130_pl.down

theorem gap7_11_6_wc_131 : testOdd (walkStepPred 6 9 0 1935549 3840000) 37 125 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_126 gap7_11_6_wo_127

theorem gap7_11_6_wc_132 : testOdd (walkStepPred 6 9 0 1935549 3840000) 73 125 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_131 gap7_11_6_wo_128

theorem gap7_11_6_wc_133 : testOdd (walkStepPred 6 9 0 1935549 3840000) 106 125 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_132 gap7_11_6_wo_129

theorem gap7_11_6_wc_134 : testOdd (walkStepPred 6 9 0 1935549 3840000) 250 125 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_133 gap7_11_6_wo_130

theorem gap7_11_6_wk_125 : walk 6 10 0 (49+2) 1935549 3840000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_134

theorem gap7_11_6_wh1_124 : (Nat.ble ((10^21-1)/49+1) 1935549 || walk 6 10 0 (49+2) 1935549 3840000) = true := or_right_true gap7_11_6_wk_125

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_135_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 1935549 3840000 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_135 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 1935549 3840000 76800 = true := gap7_11_6_wh2_135_pl.down

theorem gap7_11_6_wp49_123 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_124 gap7_11_6_wh2_135

theorem gap7_11_6_wo_122 : testOdd (walkStepPred 6 10 1 39501 76800) 1 49 = true := testOdd_one (or_right_true gap7_11_6_wp49_123)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_136_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 4 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_136 : testOdd (walkStepPred 6 10 1 39501 76800) 4 51 = true := gap7_11_6_wo_136_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_139_pl : PLift ((Nat.ble ((10^21-1)/59+1) 2330559 || walk 6 10 0 (59+2) 2330559 4608000) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_139 : (Nat.ble ((10^21-1)/59+1) 2330559 || walk 6 10 0 (59+2) 2330559 4608000) = true := gap7_11_6_wh1_139_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_143_pl : PLift (testOdd (walkStepPred 6 9 0 137502981 271948800) 100 89 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_143 : testOdd (walkStepPred 6 9 0 137502981 271948800) 100 89 = true := gap7_11_6_wo_143_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_144_pl : PLift (testOdd (walkStepPred 6 9 0 137502981 271948800) 81 289 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_144 : testOdd (walkStepPred 6 9 0 137502981 271948800) 81 289 = true := gap7_11_6_wo_144_pl.down

theorem gap7_11_6_wc_145 : testOdd (walkStepPred 6 9 0 137502981 271948800) 181 89 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_143 gap7_11_6_wo_144

theorem gap7_11_6_wk_142 : walk 6 10 0 (59+2) 137502981 271948800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_145

theorem gap7_11_6_wh1_141 : (Nat.ble ((10^21-1)/59+1) 137502981 || walk 6 10 0 (59+2) 137502981 271948800) = true := or_right_true gap7_11_6_wk_142

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_146_pl : PLift (powLoop 59 ((10^21-1)/59+1) (walk 6 10 0 (59+2)) 28 137502981 271948800 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_146 : powLoop 59 ((10^21-1)/59+1) (walk 6 10 0 (59+2)) 28 137502981 271948800 76800 = true := gap7_11_6_wh2_146_pl.down

theorem gap7_11_6_wh2_140 : powLoop 59 ((10^21-1)/59+1) (walk 6 10 0 (59+2)) 29 2330559 4608000 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_141 gap7_11_6_wh2_146

theorem gap7_11_6_wp59_138 : powLoop 59 ((10^21-1)/59+1) (walk 6 10 0 (59+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_139 gap7_11_6_wh2_140

theorem gap7_11_6_wo_137 : testOdd (walkStepPred 6 10 1 39501 76800) 1 59 = true := testOdd_one (or_right_true gap7_11_6_wp59_138)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_151_pl : PLift (testOdd (walkStepPred 6 9 0 2409561 4761600) 22 83 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_151 : testOdd (walkStepPred 6 9 0 2409561 4761600) 22 83 = true := gap7_11_6_wo_151_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_152_pl : PLift (testOdd (walkStepPred 6 9 0 2409561 4761600) 42 127 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_152 : testOdd (walkStepPred 6 9 0 2409561 4761600) 42 127 = true := gap7_11_6_wo_152_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_153_pl : PLift (testOdd (walkStepPred 6 9 0 2409561 4761600) 105 211 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_153 : testOdd (walkStepPred 6 9 0 2409561 4761600) 105 211 = true := gap7_11_6_wo_153_pl.down

theorem gap7_11_6_wc_154 : testOdd (walkStepPred 6 9 0 2409561 4761600) 64 83 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_151 gap7_11_6_wo_152

theorem gap7_11_6_wc_155 : testOdd (walkStepPred 6 9 0 2409561 4761600) 169 83 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_154 gap7_11_6_wo_153

theorem gap7_11_6_wk_150 : walk 6 10 0 (61+2) 2409561 4761600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_155

theorem gap7_11_6_wh1_149 : (Nat.ble ((10^21-1)/61+1) 2409561 || walk 6 10 0 (61+2) 2409561 4761600) = true := or_right_true gap7_11_6_wk_150

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_156_pl : PLift (powLoop 61 ((10^21-1)/61+1) (walk 6 10 0 (61+2)) 29 2409561 4761600 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_156 : powLoop 61 ((10^21-1)/61+1) (walk 6 10 0 (61+2)) 29 2409561 4761600 76800 = true := gap7_11_6_wh2_156_pl.down

theorem gap7_11_6_wp61_148 : powLoop 61 ((10^21-1)/61+1) (walk 6 10 0 (61+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_149 gap7_11_6_wh2_156

theorem gap7_11_6_wo_147 : testOdd (walkStepPred 6 10 1 39501 76800) 1 61 = true := testOdd_one (or_right_true gap7_11_6_wp61_148)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_157_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 2 63 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_157 : testOdd (walkStepPred 6 10 1 39501 76800) 2 63 = true := gap7_11_6_wo_157_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_162_pl : PLift (testOdd (walkStepPred 6 9 0 2646567 5222400) 8 75 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_162 : testOdd (walkStepPred 6 9 0 2646567 5222400) 8 75 = true := gap7_11_6_wo_162_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_163_pl : PLift (testOdd (walkStepPred 6 9 0 2646567 5222400) 6 91 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_163 : testOdd (walkStepPred 6 9 0 2646567 5222400) 6 91 = true := gap7_11_6_wo_163_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_164_pl : PLift (testOdd (walkStepPred 6 9 0 2646567 5222400) 12 103 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_164 : testOdd (walkStepPred 6 9 0 2646567 5222400) 12 103 = true := gap7_11_6_wo_164_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_165_pl : PLift (testOdd (walkStepPred 6 9 0 2646567 5222400) 15 127 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_165 : testOdd (walkStepPred 6 9 0 2646567 5222400) 15 127 = true := gap7_11_6_wo_165_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_166_pl : PLift (testOdd (walkStepPred 6 9 0 2646567 5222400) 109 157 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_166 : testOdd (walkStepPred 6 9 0 2646567 5222400) 109 157 = true := gap7_11_6_wo_166_pl.down

theorem gap7_11_6_wc_167 : testOdd (walkStepPred 6 9 0 2646567 5222400) 14 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_162 gap7_11_6_wo_163

theorem gap7_11_6_wc_168 : testOdd (walkStepPred 6 9 0 2646567 5222400) 26 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_167 gap7_11_6_wo_164

theorem gap7_11_6_wc_169 : testOdd (walkStepPred 6 9 0 2646567 5222400) 41 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_168 gap7_11_6_wo_165

theorem gap7_11_6_wc_170 : testOdd (walkStepPred 6 9 0 2646567 5222400) 150 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_169 gap7_11_6_wo_166

theorem gap7_11_6_wk_161 : walk 6 10 0 (67+2) 2646567 5222400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_170

theorem gap7_11_6_wh1_160 : (Nat.ble ((10^21-1)/67+1) 2646567 || walk 6 10 0 (67+2) 2646567 5222400) = true := or_right_true gap7_11_6_wk_161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_171_pl : PLift (powLoop 67 ((10^21-1)/67+1) (walk 6 10 0 (67+2)) 29 2646567 5222400 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_171 : powLoop 67 ((10^21-1)/67+1) (walk 6 10 0 (67+2)) 29 2646567 5222400 76800 = true := gap7_11_6_wh2_171_pl.down

theorem gap7_11_6_wp67_159 : powLoop 67 ((10^21-1)/67+1) (walk 6 10 0 (67+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_160 gap7_11_6_wh2_171

theorem gap7_11_6_wo_158 : testOdd (walkStepPred 6 10 1 39501 76800) 1 67 = true := testOdd_one (or_right_true gap7_11_6_wp67_159)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_172_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 1 69 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_172 : testOdd (walkStepPred 6 10 1 39501 76800) 1 69 = true := gap7_11_6_wo_172_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_175_pl : PLift ((Nat.ble ((10^21-1)/71+1) 2804571 || walk 6 10 0 (71+2) 2804571 5529600) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_175 : (Nat.ble ((10^21-1)/71+1) 2804571 || walk 6 10 0 (71+2) 2804571 5529600) = true := gap7_11_6_wh1_175_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_179_pl : PLift (testOdd (walkStepPred 6 9 0 199124541 392678400) 99 73 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_179 : testOdd (walkStepPred 6 9 0 199124541 392678400) 99 73 = true := gap7_11_6_wo_179_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_180_pl : PLift (testOdd (walkStepPred 6 9 0 199124541 392678400) 45 271 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_180 : testOdd (walkStepPred 6 9 0 199124541 392678400) 45 271 = true := gap7_11_6_wo_180_pl.down

theorem gap7_11_6_wc_181 : testOdd (walkStepPred 6 9 0 199124541 392678400) 144 73 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_179 gap7_11_6_wo_180

theorem gap7_11_6_wk_178 : walk 6 10 0 (71+2) 199124541 392678400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_181

theorem gap7_11_6_wh1_177 : (Nat.ble ((10^21-1)/71+1) 199124541 || walk 6 10 0 (71+2) 199124541 392678400) = true := or_right_true gap7_11_6_wk_178

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_182_pl : PLift (powLoop 71 ((10^21-1)/71+1) (walk 6 10 0 (71+2)) 28 199124541 392678400 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_182 : powLoop 71 ((10^21-1)/71+1) (walk 6 10 0 (71+2)) 28 199124541 392678400 76800 = true := gap7_11_6_wh2_182_pl.down

theorem gap7_11_6_wh2_176 : powLoop 71 ((10^21-1)/71+1) (walk 6 10 0 (71+2)) 29 2804571 5529600 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_177 gap7_11_6_wh2_182

theorem gap7_11_6_wp71_174 : powLoop 71 ((10^21-1)/71+1) (walk 6 10 0 (71+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_175 gap7_11_6_wh2_176

theorem gap7_11_6_wo_173 : testOdd (walkStepPred 6 10 1 39501 76800) 1 71 = true := testOdd_one (or_right_true gap7_11_6_wp71_174)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_187_pl : PLift (testOdd (walkStepPred 6 9 0 2883573 5683200) 8 75 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_187 : testOdd (walkStepPred 6 9 0 2883573 5683200) 8 75 = true := gap7_11_6_wo_187_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_188_pl : PLift (testOdd (walkStepPred 6 9 0 2883573 5683200) 6 91 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_188 : testOdd (walkStepPred 6 9 0 2883573 5683200) 6 91 = true := gap7_11_6_wo_188_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_189_pl : PLift (testOdd (walkStepPred 6 9 0 2883573 5683200) 30 103 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_189 : testOdd (walkStepPred 6 9 0 2883573 5683200) 30 103 = true := gap7_11_6_wo_189_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_190_pl : PLift (testOdd (walkStepPred 6 9 0 2883573 5683200) 91 163 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_190 : testOdd (walkStepPred 6 9 0 2883573 5683200) 91 163 = true := gap7_11_6_wo_190_pl.down

theorem gap7_11_6_wc_191 : testOdd (walkStepPred 6 9 0 2883573 5683200) 14 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_187 gap7_11_6_wo_188

theorem gap7_11_6_wc_192 : testOdd (walkStepPred 6 9 0 2883573 5683200) 44 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_191 gap7_11_6_wo_189

theorem gap7_11_6_wc_193 : testOdd (walkStepPred 6 9 0 2883573 5683200) 135 75 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_192 gap7_11_6_wo_190

theorem gap7_11_6_wk_186 : walk 6 10 0 (73+2) 2883573 5683200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_193

theorem gap7_11_6_wh1_185 : (Nat.ble ((10^21-1)/73+1) 2883573 || walk 6 10 0 (73+2) 2883573 5683200) = true := or_right_true gap7_11_6_wk_186

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_194_pl : PLift (powLoop 73 ((10^21-1)/73+1) (walk 6 10 0 (73+2)) 29 2883573 5683200 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_194 : powLoop 73 ((10^21-1)/73+1) (walk 6 10 0 (73+2)) 29 2883573 5683200 76800 = true := gap7_11_6_wh2_194_pl.down

theorem gap7_11_6_wp73_184 : powLoop 73 ((10^21-1)/73+1) (walk 6 10 0 (73+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_185 gap7_11_6_wh2_194

theorem gap7_11_6_wo_183 : testOdd (walkStepPred 6 10 1 39501 76800) 1 73 = true := testOdd_one (or_right_true gap7_11_6_wp73_184)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_195_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 2 75 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_195 : testOdd (walkStepPred 6 10 1 39501 76800) 2 75 = true := gap7_11_6_wo_195_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_200_pl : PLift (testOdd (walkStepPred 6 9 0 3120579 6144000) 16 81 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_200 : testOdd (walkStepPred 6 9 0 3120579 6144000) 16 81 = true := gap7_11_6_wo_200_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_201_pl : PLift (testOdd (walkStepPred 6 9 0 3120579 6144000) 106 113 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_201 : testOdd (walkStepPred 6 9 0 3120579 6144000) 106 113 = true := gap7_11_6_wo_201_pl.down

theorem gap7_11_6_wc_202 : testOdd (walkStepPred 6 9 0 3120579 6144000) 122 81 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_200 gap7_11_6_wo_201

theorem gap7_11_6_wk_199 : walk 6 10 0 (79+2) 3120579 6144000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_202

theorem gap7_11_6_wh1_198 : (Nat.ble ((10^21-1)/79+1) 3120579 || walk 6 10 0 (79+2) 3120579 6144000) = true := or_right_true gap7_11_6_wk_199

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_203_pl : PLift (powLoop 79 ((10^21-1)/79+1) (walk 6 10 0 (79+2)) 29 3120579 6144000 76800 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_203 : powLoop 79 ((10^21-1)/79+1) (walk 6 10 0 (79+2)) 29 3120579 6144000 76800 = true := gap7_11_6_wh2_203_pl.down

theorem gap7_11_6_wp79_197 : powLoop 79 ((10^21-1)/79+1) (walk 6 10 0 (79+2)) 30 39501 76800 76800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_198 gap7_11_6_wh2_203

theorem gap7_11_6_wo_196 : testOdd (walkStepPred 6 10 1 39501 76800) 1 79 = true := testOdd_one (or_right_true gap7_11_6_wp79_197)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_204_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 5 81 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_204 : testOdd (walkStepPred 6 10 1 39501 76800) 5 81 = true := gap7_11_6_wo_204_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_205_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 6 91 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_205 : testOdd (walkStepPred 6 10 1 39501 76800) 6 91 = true := gap7_11_6_wo_205_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_206_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 27 103 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_206 : testOdd (walkStepPred 6 10 1 39501 76800) 27 103 = true := gap7_11_6_wo_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_207_pl : PLift (testOdd (walkStepPred 6 10 1 39501 76800) 48 157 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_207 : testOdd (walkStepPred 6 10 1 39501 76800) 48 157 = true := gap7_11_6_wo_207_pl.down

theorem gap7_11_6_wc_208 : testOdd (walkStepPred 6 10 1 39501 76800) 4 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_94 gap7_11_6_wo_95

theorem gap7_11_6_wc_209 : testOdd (walkStepPred 6 10 1 39501 76800) 6 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_208 gap7_11_6_wo_111

theorem gap7_11_6_wc_210 : testOdd (walkStepPred 6 10 1 39501 76800) 7 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_209 gap7_11_6_wo_112

theorem gap7_11_6_wc_211 : testOdd (walkStepPred 6 10 1 39501 76800) 8 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_210 gap7_11_6_wo_122

theorem gap7_11_6_wc_212 : testOdd (walkStepPred 6 10 1 39501 76800) 12 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_211 gap7_11_6_wo_136

theorem gap7_11_6_wc_213 : testOdd (walkStepPred 6 10 1 39501 76800) 13 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_212 gap7_11_6_wo_137

theorem gap7_11_6_wc_214 : testOdd (walkStepPred 6 10 1 39501 76800) 14 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_213 gap7_11_6_wo_147

theorem gap7_11_6_wc_215 : testOdd (walkStepPred 6 10 1 39501 76800) 16 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_214 gap7_11_6_wo_157

theorem gap7_11_6_wc_216 : testOdd (walkStepPred 6 10 1 39501 76800) 17 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_215 gap7_11_6_wo_158

theorem gap7_11_6_wc_217 : testOdd (walkStepPred 6 10 1 39501 76800) 18 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_216 gap7_11_6_wo_172

theorem gap7_11_6_wc_218 : testOdd (walkStepPred 6 10 1 39501 76800) 19 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_217 gap7_11_6_wo_173

theorem gap7_11_6_wc_219 : testOdd (walkStepPred 6 10 1 39501 76800) 20 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_218 gap7_11_6_wo_183

theorem gap7_11_6_wc_220 : testOdd (walkStepPred 6 10 1 39501 76800) 22 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_219 gap7_11_6_wo_195

theorem gap7_11_6_wc_221 : testOdd (walkStepPred 6 10 1 39501 76800) 23 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_220 gap7_11_6_wo_196

theorem gap7_11_6_wc_222 : testOdd (walkStepPred 6 10 1 39501 76800) 28 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_221 gap7_11_6_wo_204

theorem gap7_11_6_wc_223 : testOdd (walkStepPred 6 10 1 39501 76800) 34 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_222 gap7_11_6_wo_205

theorem gap7_11_6_wc_224 : testOdd (walkStepPred 6 10 1 39501 76800) 61 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_223 gap7_11_6_wo_206

theorem gap7_11_6_wc_225 : testOdd (walkStepPred 6 10 1 39501 76800) 109 35 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_224 gap7_11_6_wo_207

theorem gap7_11_6_wk_93 : walk 6 11 1 (19+2) 39501 76800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_225

theorem gap7_11_6_wh1_92 : (Nat.ble ((10^21-1)/19+1) 39501 || walk 6 11 1 (19+2) 39501 76800) = true := or_right_true gap7_11_6_wk_93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_227_pl : PLift ((Nat.ble ((10^21-1)/19+1) 750519 || walk 6 11 1 (19+2) 750519 1463040) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_227 : (Nat.ble ((10^21-1)/19+1) 750519 || walk 6 11 1 (19+2) 750519 1463040) = true := gap7_11_6_wh1_227_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_231_pl : PLift (testOdd (walkStepPred 6 10 1 14259861 27801600) 17 39 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_231 : testOdd (walkStepPred 6 10 1 14259861 27801600) 17 39 = true := gap7_11_6_wo_231_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_232_pl : PLift (testOdd (walkStepPred 6 10 1 14259861 27801600) 84 73 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_232 : testOdd (walkStepPred 6 10 1 14259861 27801600) 84 73 = true := gap7_11_6_wo_232_pl.down

theorem gap7_11_6_wc_233 : testOdd (walkStepPred 6 10 1 14259861 27801600) 101 39 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_231 gap7_11_6_wo_232

theorem gap7_11_6_wk_230 : walk 6 11 1 (19+2) 14259861 27801600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_233

theorem gap7_11_6_wh1_229 : (Nat.ble ((10^21-1)/19+1) 14259861 || walk 6 11 1 (19+2) 14259861 27801600) = true := or_right_true gap7_11_6_wk_230

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_234_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 27 14259861 27801600 3840 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_234 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 27 14259861 27801600 3840 = true := gap7_11_6_wh2_234_pl.down

theorem gap7_11_6_wh2_228 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 28 750519 1463040 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_229 gap7_11_6_wh2_234

theorem gap7_11_6_wh2_226 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 39501 76800 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_227 gap7_11_6_wh2_228

theorem gap7_11_6_wp19_91 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_92 gap7_11_6_wh2_226

theorem gap7_11_6_wo_90 : testOdd (walkStepPred 6 11 2 2079 3840) 1 19 = true := testOdd_one (or_right_true gap7_11_6_wp19_91)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_235_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_235 : testOdd (walkStepPred 6 11 2 2079 3840) 4 21 = true := gap7_11_6_wo_235_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_238_pl : PLift ((Nat.ble ((10^21-1)/29+1) 60291 || walk 6 11 1 (29+2) 60291 115200) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_238 : (Nat.ble ((10^21-1)/29+1) 60291 || walk 6 11 1 (29+2) 60291 115200) = true := gap7_11_6_wh1_238_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_246_pl : PLift (testOdd (walkStepPred 6 9 0 54201609 107028480) 60 79 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_246 : testOdd (walkStepPred 6 9 0 54201609 107028480) 60 79 = true := gap7_11_6_wo_246_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_247_pl : PLift (testOdd (walkStepPred 6 9 0 54201609 107028480) 98 199 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_247 : testOdd (walkStepPred 6 9 0 54201609 107028480) 98 199 = true := gap7_11_6_wo_247_pl.down

theorem gap7_11_6_wc_248 : testOdd (walkStepPred 6 9 0 54201609 107028480) 158 79 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_246 gap7_11_6_wo_247

theorem gap7_11_6_wk_245 : walk 6 10 0 (31+2) 54201609 107028480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_248

theorem gap7_11_6_wh1_244 : (Nat.ble ((10^21-1)/31+1) 54201609 || walk 6 10 0 (31+2) 54201609 107028480) = true := or_right_true gap7_11_6_wk_245

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_249_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 54201609 107028480 3344640 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_249 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 54201609 107028480 3344640 = true := gap7_11_6_wh2_249_pl.down

theorem gap7_11_6_wp31_243 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 30 1748439 3344640 3344640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_244 gap7_11_6_wh2_249

theorem gap7_11_6_wo_242 : testOdd (walkStepPred 6 10 1 1748439 3344640) 1 31 = true := testOdd_one (or_right_true gap7_11_6_wp31_243)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_250_pl : PLift (testOdd (walkStepPred 6 10 1 1748439 3344640) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_250 : testOdd (walkStepPred 6 10 1 1748439 3344640) 8 33 = true := gap7_11_6_wo_250_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_251_pl : PLift (testOdd (walkStepPred 6 10 1 1748439 3344640) 14 49 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_251 : testOdd (walkStepPred 6 10 1 1748439 3344640) 14 49 = true := gap7_11_6_wo_251_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_252_pl : PLift (testOdd (walkStepPred 6 10 1 1748439 3344640) 31 77 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_252 : testOdd (walkStepPred 6 10 1 1748439 3344640) 31 77 = true := gap7_11_6_wo_252_pl.down

theorem gap7_11_6_wc_253 : testOdd (walkStepPred 6 10 1 1748439 3344640) 9 31 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_242 gap7_11_6_wo_250

theorem gap7_11_6_wc_254 : testOdd (walkStepPred 6 10 1 1748439 3344640) 23 31 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_253 gap7_11_6_wo_251

theorem gap7_11_6_wc_255 : testOdd (walkStepPred 6 10 1 1748439 3344640) 54 31 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_254 gap7_11_6_wo_252

theorem gap7_11_6_wk_241 : walk 6 11 1 (29+2) 1748439 3344640 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_255

theorem gap7_11_6_wh1_240 : (Nat.ble ((10^21-1)/29+1) 1748439 || walk 6 11 1 (29+2) 1748439 3344640) = true := or_right_true gap7_11_6_wk_241

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_256_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 28 1748439 3344640 3840 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_256 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 28 1748439 3344640 3840 = true := gap7_11_6_wh2_256_pl.down

theorem gap7_11_6_wh2_239 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 29 60291 115200 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_240 gap7_11_6_wh2_256

theorem gap7_11_6_wp29_237 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_238 gap7_11_6_wh2_239

theorem gap7_11_6_wo_236 : testOdd (walkStepPred 6 11 2 2079 3840) 1 29 = true := testOdd_one (or_right_true gap7_11_6_wp29_237)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_261_pl : PLift (testOdd (walkStepPred 6 10 1 64449 122880) 2 33 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_261 : testOdd (walkStepPred 6 10 1 64449 122880) 2 33 = true := gap7_11_6_wo_261_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_266_pl : PLift (testOdd (walkStepPred 6 9 0 2384613 4669440) 10 47 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_266 : testOdd (walkStepPred 6 9 0 2384613 4669440) 10 47 = true := gap7_11_6_wo_266_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_271_pl : PLift (testOdd (walkStepPred 6 8 0 159769071 317521920) 110 159 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_271 : testOdd (walkStepPred 6 8 0 159769071 317521920) 110 159 = true := gap7_11_6_wo_271_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_272_pl : PLift (testOdd (walkStepPred 6 8 0 159769071 317521920) 129 379 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_272 : testOdd (walkStepPred 6 8 0 159769071 317521920) 129 379 = true := gap7_11_6_wo_272_pl.down

theorem gap7_11_6_wc_273 : testOdd (walkStepPred 6 8 0 159769071 317521920) 239 159 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_271 gap7_11_6_wo_272

theorem gap7_11_6_wk_270 : walk 6 9 0 (67+2) 159769071 317521920 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_273

theorem gap7_11_6_wh1_269 : (Nat.ble ((10^21-1)/67+1) 159769071 || walk 6 9 0 (67+2) 159769071 317521920) = true := or_right_true gap7_11_6_wk_270

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_274_pl : PLift (powLoop 67 ((10^21-1)/67+1) (walk 6 9 0 (67+2)) 29 159769071 317521920 4669440 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_274 : powLoop 67 ((10^21-1)/67+1) (walk 6 9 0 (67+2)) 29 159769071 317521920 4669440 = true := gap7_11_6_wh2_274_pl.down

theorem gap7_11_6_wp67_268 : powLoop 67 ((10^21-1)/67+1) (walk 6 9 0 (67+2)) 30 2384613 4669440 4669440 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_269 gap7_11_6_wh2_274

theorem gap7_11_6_wo_267 : testOdd (walkStepPred 6 9 0 2384613 4669440) 1 67 = true := testOdd_one (or_right_true gap7_11_6_wp67_268)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_275_pl : PLift (testOdd (walkStepPred 6 9 0 2384613 4669440) 7 69 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_275 : testOdd (walkStepPred 6 9 0 2384613 4669440) 7 69 = true := gap7_11_6_wo_275_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_276_pl : PLift (testOdd (walkStepPred 6 9 0 2384613 4669440) 10 83 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_276 : testOdd (walkStepPred 6 9 0 2384613 4669440) 10 83 = true := gap7_11_6_wo_276_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_277_pl : PLift (testOdd (walkStepPred 6 9 0 2384613 4669440) 48 103 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_277 : testOdd (walkStepPred 6 9 0 2384613 4669440) 48 103 = true := gap7_11_6_wo_277_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_278_pl : PLift (testOdd (walkStepPred 6 9 0 2384613 4669440) 45 199 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_278 : testOdd (walkStepPred 6 9 0 2384613 4669440) 45 199 = true := gap7_11_6_wo_278_pl.down

theorem gap7_11_6_wc_279 : testOdd (walkStepPred 6 9 0 2384613 4669440) 11 47 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_266 gap7_11_6_wo_267

theorem gap7_11_6_wc_280 : testOdd (walkStepPred 6 9 0 2384613 4669440) 18 47 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_279 gap7_11_6_wo_275

theorem gap7_11_6_wc_281 : testOdd (walkStepPred 6 9 0 2384613 4669440) 28 47 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_280 gap7_11_6_wo_276

theorem gap7_11_6_wc_282 : testOdd (walkStepPred 6 9 0 2384613 4669440) 76 47 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_281 gap7_11_6_wo_277

theorem gap7_11_6_wc_283 : testOdd (walkStepPred 6 9 0 2384613 4669440) 121 47 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_282 gap7_11_6_wo_278

theorem gap7_11_6_wk_265 : walk 6 10 0 (37+2) 2384613 4669440 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_283

theorem gap7_11_6_wh1_264 : (Nat.ble ((10^21-1)/37+1) 2384613 || walk 6 10 0 (37+2) 2384613 4669440) = true := or_right_true gap7_11_6_wk_265

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_284_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 6 10 0 (37+2)) 29 2384613 4669440 122880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_284 : powLoop 37 ((10^21-1)/37+1) (walk 6 10 0 (37+2)) 29 2384613 4669440 122880 = true := gap7_11_6_wh2_284_pl.down

theorem gap7_11_6_wp37_263 : powLoop 37 ((10^21-1)/37+1) (walk 6 10 0 (37+2)) 30 64449 122880 122880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_264 gap7_11_6_wh2_284

theorem gap7_11_6_wo_262 : testOdd (walkStepPred 6 10 1 64449 122880) 1 37 = true := testOdd_one (or_right_true gap7_11_6_wp37_263)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_285_pl : PLift (testOdd (walkStepPred 6 10 1 64449 122880) 4 39 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_285 : testOdd (walkStepPred 6 10 1 64449 122880) 4 39 = true := gap7_11_6_wo_285_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_286_pl : PLift (testOdd (walkStepPred 6 10 1 64449 122880) 1 47 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_286 : testOdd (walkStepPred 6 10 1 64449 122880) 1 47 = true := gap7_11_6_wo_286_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_291_pl : PLift (testOdd (walkStepPred 6 9 0 3158001 6144000) 8 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_291 : testOdd (walkStepPred 6 9 0 3158001 6144000) 8 51 = true := gap7_11_6_wo_291_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_292_pl : PLift (testOdd (walkStepPred 6 9 0 3158001 6144000) 3 67 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_292 : testOdd (walkStepPred 6 9 0 3158001 6144000) 3 67 = true := gap7_11_6_wo_292_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_293_pl : PLift (testOdd (walkStepPred 6 9 0 3158001 6144000) 3 73 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_293 : testOdd (walkStepPred 6 9 0 3158001 6144000) 3 73 = true := gap7_11_6_wo_293_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_294_pl : PLift (testOdd (walkStepPred 6 9 0 3158001 6144000) 25 79 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_294 : testOdd (walkStepPred 6 9 0 3158001 6144000) 25 79 = true := gap7_11_6_wo_294_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_295_pl : PLift (testOdd (walkStepPred 6 9 0 3158001 6144000) 47 129 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_295 : testOdd (walkStepPred 6 9 0 3158001 6144000) 47 129 = true := gap7_11_6_wo_295_pl.down

theorem gap7_11_6_wc_296 : testOdd (walkStepPred 6 9 0 3158001 6144000) 11 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_291 gap7_11_6_wo_292

theorem gap7_11_6_wc_297 : testOdd (walkStepPred 6 9 0 3158001 6144000) 14 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_296 gap7_11_6_wo_293

theorem gap7_11_6_wc_298 : testOdd (walkStepPred 6 9 0 3158001 6144000) 39 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_297 gap7_11_6_wo_294

theorem gap7_11_6_wc_299 : testOdd (walkStepPred 6 9 0 3158001 6144000) 86 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_298 gap7_11_6_wo_295

theorem gap7_11_6_wk_290 : walk 6 10 0 (49+2) 3158001 6144000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_299

theorem gap7_11_6_wh1_289 : (Nat.ble ((10^21-1)/49+1) 3158001 || walk 6 10 0 (49+2) 3158001 6144000) = true := or_right_true gap7_11_6_wk_290

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_300_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 3158001 6144000 122880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_300 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 3158001 6144000 122880 = true := gap7_11_6_wh2_300_pl.down

theorem gap7_11_6_wp49_288 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 30 64449 122880 122880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_289 gap7_11_6_wh2_300

theorem gap7_11_6_wo_287 : testOdd (walkStepPred 6 10 1 64449 122880) 1 49 = true := testOdd_one (or_right_true gap7_11_6_wp49_288)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_301_pl : PLift (testOdd (walkStepPred 6 10 1 64449 122880) 8 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_301 : testOdd (walkStepPred 6 10 1 64449 122880) 8 51 = true := gap7_11_6_wo_301_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_306_pl : PLift (testOdd (walkStepPred 6 9 0 4318083 8355840) 44 69 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_306 : testOdd (walkStepPred 6 9 0 4318083 8355840) 44 69 = true := gap7_11_6_wo_306_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_307_pl : PLift (testOdd (walkStepPred 6 9 0 4318083 8355840) 15 157 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_307 : testOdd (walkStepPred 6 9 0 4318083 8355840) 15 157 = true := gap7_11_6_wo_307_pl.down

theorem gap7_11_6_wc_308 : testOdd (walkStepPred 6 9 0 4318083 8355840) 59 69 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_306 gap7_11_6_wo_307

theorem gap7_11_6_wk_305 : walk 6 10 0 (67+2) 4318083 8355840 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_308

theorem gap7_11_6_wh1_304 : (Nat.ble ((10^21-1)/67+1) 4318083 || walk 6 10 0 (67+2) 4318083 8355840) = true := or_right_true gap7_11_6_wk_305

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_309_pl : PLift (powLoop 67 ((10^21-1)/67+1) (walk 6 10 0 (67+2)) 29 4318083 8355840 122880 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_309 : powLoop 67 ((10^21-1)/67+1) (walk 6 10 0 (67+2)) 29 4318083 8355840 122880 = true := gap7_11_6_wh2_309_pl.down

theorem gap7_11_6_wp67_303 : powLoop 67 ((10^21-1)/67+1) (walk 6 10 0 (67+2)) 30 64449 122880 122880 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_304 gap7_11_6_wh2_309

theorem gap7_11_6_wo_302 : testOdd (walkStepPred 6 10 1 64449 122880) 1 67 = true := testOdd_one (or_right_true gap7_11_6_wp67_303)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_310_pl : PLift (testOdd (walkStepPred 6 10 1 64449 122880) 5 69 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_310 : testOdd (walkStepPred 6 10 1 64449 122880) 5 69 = true := gap7_11_6_wo_310_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_311_pl : PLift (testOdd (walkStepPred 6 10 1 64449 122880) 38 79 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_311 : testOdd (walkStepPred 6 10 1 64449 122880) 38 79 = true := gap7_11_6_wo_311_pl.down

theorem gap7_11_6_wc_312 : testOdd (walkStepPred 6 10 1 64449 122880) 3 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_261 gap7_11_6_wo_262

theorem gap7_11_6_wc_313 : testOdd (walkStepPred 6 10 1 64449 122880) 7 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_312 gap7_11_6_wo_285

theorem gap7_11_6_wc_314 : testOdd (walkStepPred 6 10 1 64449 122880) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_313 gap7_11_6_wo_286

theorem gap7_11_6_wc_315 : testOdd (walkStepPred 6 10 1 64449 122880) 9 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_314 gap7_11_6_wo_287

theorem gap7_11_6_wc_316 : testOdd (walkStepPred 6 10 1 64449 122880) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_315 gap7_11_6_wo_301

theorem gap7_11_6_wc_317 : testOdd (walkStepPred 6 10 1 64449 122880) 18 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_316 gap7_11_6_wo_302

theorem gap7_11_6_wc_318 : testOdd (walkStepPred 6 10 1 64449 122880) 23 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_317 gap7_11_6_wo_310

theorem gap7_11_6_wc_319 : testOdd (walkStepPred 6 10 1 64449 122880) 61 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_318 gap7_11_6_wo_311

theorem gap7_11_6_wk_260 : walk 6 11 1 (31+2) 64449 122880 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_319

theorem gap7_11_6_wh1_259 : (Nat.ble ((10^21-1)/31+1) 64449 || walk 6 11 1 (31+2) 64449 122880) = true := or_right_true gap7_11_6_wk_260

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_320_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 64449 122880 3840 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_320 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 64449 122880 3840 = true := gap7_11_6_wh2_320_pl.down

theorem gap7_11_6_wp31_258 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_259 gap7_11_6_wh2_320

theorem gap7_11_6_wo_257 : testOdd (walkStepPred 6 11 2 2079 3840) 1 31 = true := testOdd_one (or_right_true gap7_11_6_wp31_258)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_321_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 2 33 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_321 : testOdd (walkStepPred 6 11 2 2079 3840) 2 33 = true := gap7_11_6_wo_321_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_326_pl : PLift (testOdd (walkStepPred 6 10 1 76923 145920) 5 39 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_326 : testOdd (walkStepPred 6 10 1 76923 145920) 5 39 = true := gap7_11_6_wo_326_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_331_pl : PLift (testOdd (walkStepPred 6 9 0 3769227 7296000) 8 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_331 : testOdd (walkStepPred 6 9 0 3769227 7296000) 8 51 = true := gap7_11_6_wo_331_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_332_pl : PLift (testOdd (walkStepPred 6 9 0 3769227 7296000) 12 67 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_332 : testOdd (walkStepPred 6 9 0 3769227 7296000) 12 67 = true := gap7_11_6_wo_332_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_333_pl : PLift (testOdd (walkStepPred 6 9 0 3769227 7296000) 51 91 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_333 : testOdd (walkStepPred 6 9 0 3769227 7296000) 51 91 = true := gap7_11_6_wo_333_pl.down

theorem gap7_11_6_wc_334 : testOdd (walkStepPred 6 9 0 3769227 7296000) 20 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_331 gap7_11_6_wo_332

theorem gap7_11_6_wc_335 : testOdd (walkStepPred 6 9 0 3769227 7296000) 71 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_334 gap7_11_6_wo_333

theorem gap7_11_6_wk_330 : walk 6 10 0 (49+2) 3769227 7296000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_335

theorem gap7_11_6_wh1_329 : (Nat.ble ((10^21-1)/49+1) 3769227 || walk 6 10 0 (49+2) 3769227 7296000) = true := or_right_true gap7_11_6_wk_330

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_336_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 3769227 7296000 145920 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_336 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 3769227 7296000 145920 = true := gap7_11_6_wh2_336_pl.down

theorem gap7_11_6_wp49_328 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 30 76923 145920 145920 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_329 gap7_11_6_wh2_336

theorem gap7_11_6_wo_327 : testOdd (walkStepPred 6 10 1 76923 145920) 1 49 = true := testOdd_one (or_right_true gap7_11_6_wp49_328)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_337_pl : PLift (testOdd (walkStepPred 6 10 1 76923 145920) 8 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_337 : testOdd (walkStepPred 6 10 1 76923 145920) 8 51 = true := gap7_11_6_wo_337_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_338_pl : PLift (testOdd (walkStepPred 6 10 1 76923 145920) 37 67 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_338 : testOdd (walkStepPred 6 10 1 76923 145920) 37 67 = true := gap7_11_6_wo_338_pl.down

theorem gap7_11_6_wc_339 : testOdd (walkStepPred 6 10 1 76923 145920) 6 39 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_326 gap7_11_6_wo_327

theorem gap7_11_6_wc_340 : testOdd (walkStepPred 6 10 1 76923 145920) 14 39 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_339 gap7_11_6_wo_337

theorem gap7_11_6_wc_341 : testOdd (walkStepPred 6 10 1 76923 145920) 51 39 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_340 gap7_11_6_wo_338

theorem gap7_11_6_wk_325 : walk 6 11 1 (37+2) 76923 145920 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_341

theorem gap7_11_6_wh1_324 : (Nat.ble ((10^21-1)/37+1) 76923 || walk 6 11 1 (37+2) 76923 145920) = true := or_right_true gap7_11_6_wk_325

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_342_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 6 11 1 (37+2)) 29 76923 145920 3840 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_342 : powLoop 37 ((10^21-1)/37+1) (walk 6 11 1 (37+2)) 29 76923 145920 3840 = true := gap7_11_6_wh2_342_pl.down

theorem gap7_11_6_wp37_323 : powLoop 37 ((10^21-1)/37+1) (walk 6 11 1 (37+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_324 gap7_11_6_wh2_342

theorem gap7_11_6_wo_322 : testOdd (walkStepPred 6 11 2 2079 3840) 1 37 = true := testOdd_one (or_right_true gap7_11_6_wp37_323)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_343_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 2 39 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_343 : testOdd (walkStepPred 6 11 2 2079 3840) 2 39 = true := gap7_11_6_wo_343_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_344_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 3 43 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_344 : testOdd (walkStepPred 6 11 2 2079 3840) 3 43 = true := gap7_11_6_wo_344_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_349_pl : PLift (testOdd (walkStepPred 6 10 1 101871 192000) 8 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_349 : testOdd (walkStepPred 6 10 1 101871 192000) 8 51 = true := gap7_11_6_wo_349_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_350_pl : PLift (testOdd (walkStepPred 6 10 1 101871 192000) 30 67 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_350 : testOdd (walkStepPred 6 10 1 101871 192000) 30 67 = true := gap7_11_6_wo_350_pl.down

theorem gap7_11_6_wc_351 : testOdd (walkStepPred 6 10 1 101871 192000) 38 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_349 gap7_11_6_wo_350

theorem gap7_11_6_wk_348 : walk 6 11 1 (49+2) 101871 192000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_351

theorem gap7_11_6_wh1_347 : (Nat.ble ((10^21-1)/49+1) 101871 || walk 6 11 1 (49+2) 101871 192000) = true := or_right_true gap7_11_6_wk_348

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_352_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 6 11 1 (49+2)) 29 101871 192000 3840 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_352 : powLoop 49 ((10^21-1)/49+1) (walk 6 11 1 (49+2)) 29 101871 192000 3840 = true := gap7_11_6_wh2_352_pl.down

theorem gap7_11_6_wp49_346 : powLoop 49 ((10^21-1)/49+1) (walk 6 11 1 (49+2)) 30 2079 3840 3840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_347 gap7_11_6_wh2_352

theorem gap7_11_6_wo_345 : testOdd (walkStepPred 6 11 2 2079 3840) 1 49 = true := testOdd_one (or_right_true gap7_11_6_wp49_346)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_353_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 8 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_353 : testOdd (walkStepPred 6 11 2 2079 3840) 8 51 = true := gap7_11_6_wo_353_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_354_pl : PLift (testOdd (walkStepPred 6 11 2 2079 3840) 23 67 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_354 : testOdd (walkStepPred 6 11 2 2079 3840) 23 67 = true := gap7_11_6_wo_354_pl.down

theorem gap7_11_6_wc_355 : testOdd (walkStepPred 6 11 2 2079 3840) 3 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_4 gap7_11_6_wo_5

theorem gap7_11_6_wc_356 : testOdd (walkStepPred 6 11 2 2079 3840) 4 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_355 gap7_11_6_wo_90

theorem gap7_11_6_wc_357 : testOdd (walkStepPred 6 11 2 2079 3840) 8 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_356 gap7_11_6_wo_235

theorem gap7_11_6_wc_358 : testOdd (walkStepPred 6 11 2 2079 3840) 9 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_357 gap7_11_6_wo_236

theorem gap7_11_6_wc_359 : testOdd (walkStepPred 6 11 2 2079 3840) 10 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_358 gap7_11_6_wo_257

theorem gap7_11_6_wc_360 : testOdd (walkStepPred 6 11 2 2079 3840) 12 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_359 gap7_11_6_wo_321

theorem gap7_11_6_wc_361 : testOdd (walkStepPred 6 11 2 2079 3840) 13 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_360 gap7_11_6_wo_322

theorem gap7_11_6_wc_362 : testOdd (walkStepPred 6 11 2 2079 3840) 15 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_361 gap7_11_6_wo_343

theorem gap7_11_6_wc_363 : testOdd (walkStepPred 6 11 2 2079 3840) 18 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_362 gap7_11_6_wo_344

theorem gap7_11_6_wc_364 : testOdd (walkStepPred 6 11 2 2079 3840) 19 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_363 gap7_11_6_wo_345

theorem gap7_11_6_wc_365 : testOdd (walkStepPred 6 11 2 2079 3840) 27 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_364 gap7_11_6_wo_353

theorem gap7_11_6_wc_366 : testOdd (walkStepPred 6 11 2 2079 3840) 50 13 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_365 gap7_11_6_wo_354

theorem gap7_11_6_w12_3 : walk 6 12 2 (case7_11.q+2) 2079 3840 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_366

theorem gap7_11_6_GL1h1_2 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2079 || (gapBody case7_11 6) 2079 3840) = true := or_right_true (or_right_true gap7_11_6_w12_3)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_GL1h1_368_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (gapBody case7_11 6) 22869 42560) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_GL1h1_368 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (gapBody case7_11 6) 22869 42560) = true := gap7_11_6_GL1h1_368_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_372_pl : PLift (testOdd (walkStepPred 6 11 2 251559 468480) 1 15 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_372 : testOdd (walkStepPred 6 11 2 251559 468480) 1 15 = true := gap7_11_6_wo_372_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh1_375_pl : PLift ((Nat.ble ((10^21-1)/17+1) 4276503 || walk 6 11 1 (17+2) 4276503 8432640) = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh1_375 : (Nat.ble ((10^21-1)/17+1) 4276503 || walk 6 11 1 (17+2) 4276503 8432640) = true := gap7_11_6_wh1_375_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_379_pl : PLift (testOdd (walkStepPred 6 10 1 72700551 143823360) 92 93 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_379 : testOdd (walkStepPred 6 10 1 72700551 143823360) 92 93 = true := gap7_11_6_wo_379_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_380_pl : PLift (testOdd (walkStepPred 6 10 1 72700551 143823360) 94 277 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_380 : testOdd (walkStepPred 6 10 1 72700551 143823360) 94 277 = true := gap7_11_6_wo_380_pl.down

theorem gap7_11_6_wc_381 : testOdd (walkStepPred 6 10 1 72700551 143823360) 186 93 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_379 gap7_11_6_wo_380

theorem gap7_11_6_wk_378 : walk 6 11 1 (17+2) 72700551 143823360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_381

theorem gap7_11_6_wh1_377 : (Nat.ble ((10^21-1)/17+1) 72700551 || walk 6 11 1 (17+2) 72700551 143823360) = true := or_right_true gap7_11_6_wk_378

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_382_pl : PLift (powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 28 72700551 143823360 468480 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_382 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 28 72700551 143823360 468480 = true := gap7_11_6_wh2_382_pl.down

theorem gap7_11_6_wh2_376 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 29 4276503 8432640 468480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_377 gap7_11_6_wh2_382

theorem gap7_11_6_wp17_374 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 30 251559 468480 468480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_375 gap7_11_6_wh2_376

theorem gap7_11_6_wo_373 : testOdd (walkStepPred 6 11 2 251559 468480) 1 17 = true := testOdd_one (or_right_true gap7_11_6_wp17_374)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_387_pl : PLift (testOdd (walkStepPred 6 10 1 4779621 9369600) 20 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_387 : testOdd (walkStepPred 6 10 1 4779621 9369600) 20 51 = true := gap7_11_6_wo_387_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_388_pl : PLift (testOdd (walkStepPred 6 10 1 4779621 9369600) 82 91 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_388 : testOdd (walkStepPred 6 10 1 4779621 9369600) 82 91 = true := gap7_11_6_wo_388_pl.down

theorem gap7_11_6_wc_389 : testOdd (walkStepPred 6 10 1 4779621 9369600) 102 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_387 gap7_11_6_wo_388

theorem gap7_11_6_wk_386 : walk 6 11 1 (19+2) 4779621 9369600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_389

theorem gap7_11_6_wh1_385 : (Nat.ble ((10^21-1)/19+1) 4779621 || walk 6 11 1 (19+2) 4779621 9369600) = true := or_right_true gap7_11_6_wk_386

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_390_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 4779621 9369600 468480 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_390 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 4779621 9369600 468480 = true := gap7_11_6_wh2_390_pl.down

theorem gap7_11_6_wp19_384 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 251559 468480 468480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_385 gap7_11_6_wh2_390

theorem gap7_11_6_wo_383 : testOdd (walkStepPred 6 11 2 251559 468480) 1 19 = true := testOdd_one (or_right_true gap7_11_6_wp19_384)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_391_pl : PLift (testOdd (walkStepPred 6 11 2 251559 468480) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_391 : testOdd (walkStepPred 6 11 2 251559 468480) 5 21 = true := gap7_11_6_wo_391_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_396_pl : PLift (testOdd (walkStepPred 6 10 1 7798329 14991360) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_396 : testOdd (walkStepPred 6 10 1 7798329 14991360) 8 33 = true := gap7_11_6_wo_396_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_397_pl : PLift (testOdd (walkStepPred 6 10 1 7798329 14991360) 21 49 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_397 : testOdd (walkStepPred 6 10 1 7798329 14991360) 21 49 = true := gap7_11_6_wo_397_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_398_pl : PLift (testOdd (walkStepPred 6 10 1 7798329 14991360) 33 91 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_398 : testOdd (walkStepPred 6 10 1 7798329 14991360) 33 91 = true := gap7_11_6_wo_398_pl.down

theorem gap7_11_6_wc_399 : testOdd (walkStepPred 6 10 1 7798329 14991360) 29 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_396 gap7_11_6_wo_397

theorem gap7_11_6_wc_400 : testOdd (walkStepPred 6 10 1 7798329 14991360) 62 33 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_399 gap7_11_6_wo_398

theorem gap7_11_6_wk_395 : walk 6 11 1 (31+2) 7798329 14991360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_400

theorem gap7_11_6_wh1_394 : (Nat.ble ((10^21-1)/31+1) 7798329 || walk 6 11 1 (31+2) 7798329 14991360) = true := or_right_true gap7_11_6_wk_395

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_401_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 7798329 14991360 468480 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_401 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 7798329 14991360 468480 = true := gap7_11_6_wh2_401_pl.down

theorem gap7_11_6_wp31_393 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 30 251559 468480 468480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_394 gap7_11_6_wh2_401

theorem gap7_11_6_wo_392 : testOdd (walkStepPred 6 11 2 251559 468480) 1 31 = true := testOdd_one (or_right_true gap7_11_6_wp31_393)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_402_pl : PLift (testOdd (walkStepPred 6 11 2 251559 468480) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_402 : testOdd (walkStepPred 6 11 2 251559 468480) 7 33 = true := gap7_11_6_wo_402_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_403_pl : PLift (testOdd (walkStepPred 6 11 2 251559 468480) 29 47 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_403 : testOdd (walkStepPred 6 11 2 251559 468480) 29 47 = true := gap7_11_6_wo_403_pl.down

theorem gap7_11_6_wc_404 : testOdd (walkStepPred 6 11 2 251559 468480) 2 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_372 gap7_11_6_wo_373

theorem gap7_11_6_wc_405 : testOdd (walkStepPred 6 11 2 251559 468480) 3 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_404 gap7_11_6_wo_383

theorem gap7_11_6_wc_406 : testOdd (walkStepPred 6 11 2 251559 468480) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_405 gap7_11_6_wo_391

theorem gap7_11_6_wc_407 : testOdd (walkStepPred 6 11 2 251559 468480) 9 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_406 gap7_11_6_wo_392

theorem gap7_11_6_wc_408 : testOdd (walkStepPred 6 11 2 251559 468480) 16 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_407 gap7_11_6_wo_402

theorem gap7_11_6_wc_409 : testOdd (walkStepPred 6 11 2 251559 468480) 45 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_408 gap7_11_6_wo_403

theorem gap7_11_6_w12_371 : walk 6 12 2 (case7_11.q+2) 251559 468480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_409

theorem gap7_11_6_GL1h1_370 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 251559 || (gapBody case7_11 6) 251559 468480) = true := or_right_true (or_right_true gap7_11_6_w12_371)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_413_pl : PLift (testOdd (walkStepPred 6 11 2 2767149 5153600) 2 15 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_413 : testOdd (walkStepPred 6 11 2 2767149 5153600) 2 15 = true := gap7_11_6_wo_413_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_418_pl : PLift (testOdd (walkStepPred 6 10 1 52575831 103072000) 38 51 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_418 : testOdd (walkStepPred 6 10 1 52575831 103072000) 38 51 = true := gap7_11_6_wo_418_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_419_pl : PLift (testOdd (walkStepPred 6 10 1 52575831 103072000) 64 127 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_419 : testOdd (walkStepPred 6 10 1 52575831 103072000) 64 127 = true := gap7_11_6_wo_419_pl.down

theorem gap7_11_6_wc_420 : testOdd (walkStepPred 6 10 1 52575831 103072000) 102 51 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_418 gap7_11_6_wo_419

theorem gap7_11_6_wk_417 : walk 6 11 1 (19+2) 52575831 103072000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_420

theorem gap7_11_6_wh1_416 : (Nat.ble ((10^21-1)/19+1) 52575831 || walk 6 11 1 (19+2) 52575831 103072000) = true := or_right_true gap7_11_6_wk_417

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wh2_421_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 52575831 103072000 5153600 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wh2_421 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 52575831 103072000 5153600 = true := gap7_11_6_wh2_421_pl.down

theorem gap7_11_6_wp19_415 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 2767149 5153600 5153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_wh1_416 gap7_11_6_wh2_421

theorem gap7_11_6_wo_414 : testOdd (walkStepPred 6 11 2 2767149 5153600) 1 19 = true := testOdd_one (or_right_true gap7_11_6_wp19_415)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_422_pl : PLift (testOdd (walkStepPred 6 11 2 2767149 5153600) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_422 : testOdd (walkStepPred 6 11 2 2767149 5153600) 4 21 = true := gap7_11_6_wo_422_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_423_pl : PLift (testOdd (walkStepPred 6 11 2 2767149 5153600) 1 29 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_423 : testOdd (walkStepPred 6 11 2 2767149 5153600) 1 29 = true := gap7_11_6_wo_423_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_424_pl : PLift (testOdd (walkStepPred 6 11 2 2767149 5153600) 3 31 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_424 : testOdd (walkStepPred 6 11 2 2767149 5153600) 3 31 = true := gap7_11_6_wo_424_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_425_pl : PLift (testOdd (walkStepPred 6 11 2 2767149 5153600) 6 37 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_425 : testOdd (walkStepPred 6 11 2 2767149 5153600) 6 37 = true := gap7_11_6_wo_425_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_wo_426_pl : PLift (testOdd (walkStepPred 6 11 2 2767149 5153600) 28 49 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_wo_426 : testOdd (walkStepPred 6 11 2 2767149 5153600) 28 49 = true := gap7_11_6_wo_426_pl.down

theorem gap7_11_6_wc_427 : testOdd (walkStepPred 6 11 2 2767149 5153600) 3 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wo_413 gap7_11_6_wo_414

theorem gap7_11_6_wc_428 : testOdd (walkStepPred 6 11 2 2767149 5153600) 7 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_427 gap7_11_6_wo_422

theorem gap7_11_6_wc_429 : testOdd (walkStepPred 6 11 2 2767149 5153600) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_428 gap7_11_6_wo_423

theorem gap7_11_6_wc_430 : testOdd (walkStepPred 6 11 2 2767149 5153600) 11 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_429 gap7_11_6_wo_424

theorem gap7_11_6_wc_431 : testOdd (walkStepPred 6 11 2 2767149 5153600) 17 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_430 gap7_11_6_wo_425

theorem gap7_11_6_wc_432 : testOdd (walkStepPred 6 11 2 2767149 5153600) 45 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_6_wc_431 gap7_11_6_wo_426

theorem gap7_11_6_w12_412 : walk 6 12 2 (case7_11.q+2) 2767149 5153600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_6_wc_432

theorem gap7_11_6_GL1h1_411 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2767149 || (gapBody case7_11 6) 2767149 5153600) = true := or_right_true (or_right_true gap7_11_6_w12_412)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_6_GL1h2_433_pl : PLift (powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 6) 26 2767149 5153600 320 = true) := ⟨by decide +kernel⟩
theorem gap7_11_6_GL1h2_433 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 6) 26 2767149 5153600 320 = true := gap7_11_6_GL1h2_433_pl.down

theorem gap7_11_6_GL1h2_410 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 6) 27 251559 468480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_GL1h1_411 gap7_11_6_GL1h2_433

theorem gap7_11_6_GL1h2_369 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 6) 28 22869 42560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_GL1h1_370 gap7_11_6_GL1h2_410

theorem gap7_11_6_GL1h2_367 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 6) 29 2079 3840 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_GL1h1_368 gap7_11_6_GL1h2_369

theorem gap7_11_6_gtop_1 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_6_GL1h1_2 gap7_11_6_GL1h2_367

theorem gap7_11_6 : scanGap case7_11 6 = true := gap7_11_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_GL1h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2079 || (gapBody case7_11 26) 2079 3840) = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_GL1h1_2 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2079 || (gapBody case7_11 26) 2079 3840) = true := gap7_11_26_GL1h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (gapBody case7_11 26) 22869 42560) = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 22869 || (gapBody case7_11 26) 22869 42560) = true := gap7_11_26_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_GL1h1_6_pl : PLift ((Nat.ble ((10^21-1)/(case7_11.q^2)+1) 251559 || (gapBody case7_11 26) 251559 468480) = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_GL1h1_6 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 251559 || (gapBody case7_11 26) 251559 468480) = true := gap7_11_26_GL1h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_wo_10_pl : PLift (testOdd (walkStepPred 26 11 2 2767149 5153600) 2 15 = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_wo_10 : testOdd (walkStepPred 26 11 2 2767149 5153600) 2 15 = true := gap7_11_26_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_wo_11_pl : PLift (testOdd (walkStepPred 26 11 2 2767149 5153600) 6 19 = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_wo_11 : testOdd (walkStepPred 26 11 2 2767149 5153600) 6 19 = true := gap7_11_26_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_wo_12_pl : PLift (testOdd (walkStepPred 26 11 2 2767149 5153600) 15 31 = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_wo_12 : testOdd (walkStepPred 26 11 2 2767149 5153600) 15 31 = true := gap7_11_26_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_wo_13_pl : PLift (testOdd (walkStepPred 26 11 2 2767149 5153600) 22 61 = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_wo_13 : testOdd (walkStepPred 26 11 2 2767149 5153600) 22 61 = true := gap7_11_26_wo_13_pl.down

theorem gap7_11_26_wc_14 : testOdd (walkStepPred 26 11 2 2767149 5153600) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_26_wo_10 gap7_11_26_wo_11

theorem gap7_11_26_wc_15 : testOdd (walkStepPred 26 11 2 2767149 5153600) 23 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_26_wc_14 gap7_11_26_wo_12

theorem gap7_11_26_wc_16 : testOdd (walkStepPred 26 11 2 2767149 5153600) 45 15 = true := testOdd_split_eq (by decide) (by decide) gap7_11_26_wc_15 gap7_11_26_wo_13

theorem gap7_11_26_w12_9 : walk 26 12 2 (case7_11.q+2) 2767149 5153600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_11_26_wc_16

theorem gap7_11_26_GL1h1_8 : (Nat.ble ((10^21-1)/(case7_11.q^2)+1) 2767149 || (gapBody case7_11 26) 2767149 5153600) = true := or_right_true (or_right_true gap7_11_26_w12_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_11_26_GL1h2_17_pl : PLift (powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 26) 26 2767149 5153600 320 = true) := ⟨by decide +kernel⟩
theorem gap7_11_26_GL1h2_17 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 26) 26 2767149 5153600 320 = true := gap7_11_26_GL1h2_17_pl.down

theorem gap7_11_26_GL1h2_7 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 26) 27 251559 468480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_26_GL1h1_8 gap7_11_26_GL1h2_17

theorem gap7_11_26_GL1h2_5 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 26) 28 22869 42560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_26_GL1h1_6 gap7_11_26_GL1h2_7

theorem gap7_11_26_GL1h2_3 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 26) 29 2079 3840 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_26_GL1h1_4 gap7_11_26_GL1h2_5

theorem gap7_11_26_gtop_1 : powLoop case7_11.q ((10^21-1)/(case7_11.q^2)+1) (gapBody case7_11 26) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_11_26_GL1h1_2 gap7_11_26_GL1h2_3

theorem gap7_11_26 : scanGap case7_11 26 = true := gap7_11_26_gtop_1

theorem scan7_11 : ScanOK case7_11 := ⟨boot7_11, fun z hz => by
  simp only [case7_11, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap7_11_2
  · exact gap7_11_5
  · exact gap7_11_6
  · exact gap7_11_26
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed7_11, scan7_11⟩, by simp⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro b q exp3 hn5b h7b h11b hn49b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b h7b h11b hn49b bound odd abundant primitive card)
