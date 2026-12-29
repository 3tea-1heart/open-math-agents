import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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

def caseMult (C : Case) : ℕ := if isTight C then 16 else 48

def caseMinM (C : Case) : ℕ := if isTight C then 6237 else 6237

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))

def scanBoot (C : Case) :=
  let h := 3^4
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 4) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let h := 3^4
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 4*C.p + powerSum 3 4) fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let h := 3^4
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (h*C.p) (powerSum 3 4*C.p + powerSum 3 4) (powerSum 3 4)

def scanGap (C : Case) (z : ℕ) :=
  let h := 3^4
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 4) fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let h := 3^4
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 4*C.p + powerSum 3 4) fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let h := 3^4
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s) 29 (h*C.p) (powerSum 3 4*C.p + powerSum 3 4) (powerSum 3 4)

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
def Case.base (C : Case) := 81*C.p*C.q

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
  small : ∀ z ∈ C.gaps, z ≤ 50
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 11 ≤ C.q) ∧ g ≤ 50 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 12) C.base p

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
  by_cases ht : isTight C = true
  · have hmult : caseMult C = 16 := by simp [caseMult, ht]
    rw [hmult] at size
    exact tight_reserve sc hp ht pl size.2 nd
  · have hmult : caseMult C = 48 := by simp [caseMult, ht]
    have hmin : caseMinM C = 6237 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
    by_cases h : 25 < p
    · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
    · exact reserve_at (a:=4) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz; have := hm.lower.2; omega)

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

def case7_19 : Case := ⟨7,19,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def casesList := [case7_19]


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
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap (caseMinM C) (caseMult C) i b m s = true)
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
    have hminC : caseMinM C ≤ 13365 := by unfold caseMinM; split <;> decide
    have hmultC : caseMult C ≤ 48 := by unfold caseMult; split <;> decide
    have w := width hminC hmultC ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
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
    a*b*pMin c r ≤ 12345679012345679012 ∧
    162*((a-1)*(b-1)*pDen c r) < 121*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 12345679012345679012)
    (hi : 162*number ((p,i)::(q,j)::xs) < 121*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (162:ℚ)/121 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 121]; exact hi : 162*number ys < divisorSum ys*121)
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
  have ub : (162:ℚ)/121 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (121:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p' q' : ℕ} (hcond : p' = 7) (hq_eq : q' = 19) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case7_19, List.mem_cons_self, hcond, hq_eq⟩

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : n.factorization 3 = 4) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 12345679012345679012 ∧ 162*number xs < 121*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : a = 4 := hexp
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
  have low : 162*number xs<121*divisorSum xs := by
    rw [a9] at abundant
    rw [show powerSum 3 4 = 121 by decide, show 3^4 = 81 by decide] at abundant
    omega
  have powCap : 81 ≤ 3^a := by rw [a9]; decide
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
    (a5 : 4≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-4)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-4))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-4))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=81*3^(a-4) := by
    rw [show (81:ℕ)=3^4 by decide,←pow_add,show 4+(a-4)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j)
    (lt : 3^4*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^4*C.p^i*C.q^j
    let s := powerSum 3 4*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^4*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have b₁ := powers_sound (by omega) ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok.1
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have g₁ := powers_sound (by omega) ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) (ok.2 z hz)
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^4*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^4*C.p^i*C.q^j
    let s := powerSum 3 4*powerSum C.p i*powerSum C.q j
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
    have h₃ := h.extend (j:=4) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) (by omega) pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=4) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v : 81 ≤ 3^4 := by decide
    have h : 6237 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 81≤powerSum 3 4 := (by decide : 81 ≤ 3^4).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 4*powerSum C.p i) (sPos qp.pos j)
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
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 4)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 7) (hq_eq : q = 19) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim aeq coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have fit7 : TailFits 7 ((p,i)::(q,j)::(t,e)::xs) := ⟨by omega, fit.2⟩
    have ub := pMin_le fit7
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (pMin_mono_length (by decide : 1≤7) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 7 14≤12345679012345679012) h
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
  have nform : n=3^4*C.p^i*C.q^j*number ((t,e)::xs) := by
    rw [← aeq]; simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 4) (hn5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hn17b : ¬ 17 ∣ b) (h19b : 19 ∣ b)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  revert h19b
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
  have aeq : n.factorization 3 = 4 := by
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
      have hppr : p.Prime := tail.2.2.1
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
  have hv_ne13 : v ≠ 13 := fun h => hn13b (h ▸ hvb)
  have hv_ne17 : v ≠ 17 := fun h => hn17b (h ▸ hvb)
  intro h19b
  have hv_eq : v = 19 := by
    have hvn : 19 ∣ n := dvd_mul_of_dvd_left h19b _
    have hvmem : (19, n.factorization 19) ∈ (v, l) :: (t, e) :: ys := by
      have h : (19, n.factorization 19) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 19 = p at this; linarith
        · exact h
    rcases List.mem_cons.mp hvmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 19 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have hvodd : Odd v := tail.2.2.2.2.2.2.2.2.1
      obtain ⟨k, hk⟩ := hvodd
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
      clear h7b h19b; omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_pl : PLift (Seeded case7_19) := ⟨
  start (g:=45) (k:=161) (n:=3411) (last:=63)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 63]) (D:=[81, 133, 171, 189, 399, 513, 567, 1197]) (by decide +kernel)⟩
theorem seed7_19 : Seeded case7_19 := seed7_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_6_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_6 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 1 21 = true := boot7_19_bo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_11_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 6 25 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_11 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 6 25 = true := boot7_19_bo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_12_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 8 37 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_12 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 8 37 = true := boot7_19_bo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_13_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 33 53 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_13 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 33 53 = true := boot7_19_bo_13_pl.down

theorem boot7_19_bc_14 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 14 25 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bo_11 boot7_19_bo_12

theorem boot7_19_bc_15 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 247779 464640) 47 25 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bc_14 boot7_19_bo_13

theorem boot7_19_bt_10 : bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (23+2) 247779 464640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_bc_15

theorem boot7_19_bh1_9 : (Nat.ble 220000000000 247779 || bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (23+2) 247779 464640) = true := or_right_true boot7_19_bt_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bh2_16_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (23+2)) 29 247779 464640 19360 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bh2_16 : powLoop 23 220000000000 (bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (23+2)) 29 247779 464640 19360 = true := boot7_19_bh2_16_pl.down

theorem boot7_19_bp23_8 : powLoop 23 220000000000 (bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (23+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_bh1_9 boot7_19_bh2_16

theorem boot7_19_bo_7 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 1 23 = true := testOdd_one (or_right_true boot7_19_bp23_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_17_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_17 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 2 25 = true := boot7_19_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_22_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 312417 580800) 15 31 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_22 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 312417 580800) 15 31 = true := boot7_19_bo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_23_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 312417 580800) 22 61 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_23 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 312417 580800) 22 61 = true := boot7_19_bo_23_pl.down

theorem boot7_19_bc_24 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 6 312417 580800) 37 31 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bo_22 boot7_19_bo_23

theorem boot7_19_bt_21 : bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (29+2) 312417 580800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_bc_24

theorem boot7_19_bh1_20 : (Nat.ble 220000000000 312417 || bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (29+2) 312417 580800) = true := or_right_true boot7_19_bt_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bh2_25_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (29+2)) 29 312417 580800 19360 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bh2_25 : powLoop 29 220000000000 (bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (29+2)) 29 312417 580800 19360 = true := boot7_19_bh2_25_pl.down

theorem boot7_19_bp29_19 : powLoop 29 220000000000 (bootstrap (caseMinM case7_19) (caseMult case7_19) 7 (29+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_bh1_20 boot7_19_bh2_25

theorem boot7_19_bo_18 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 1 29 = true := testOdd_one (or_right_true boot7_19_bp29_19)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_26_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_26 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 3 31 = true := boot7_19_bo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_27_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 3 37 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_27 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 3 37 = true := boot7_19_bo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_28_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 19 43 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_28 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 19 43 = true := boot7_19_bo_28_pl.down

theorem boot7_19_bc_29 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 2 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bo_6 boot7_19_bo_7

theorem boot7_19_bc_30 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 4 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bc_29 boot7_19_bo_17

theorem boot7_19_bc_31 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 5 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bc_30 boot7_19_bo_18

theorem boot7_19_bc_32 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 8 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bc_31 boot7_19_bo_26

theorem boot7_19_bc_33 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 11 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bc_32 boot7_19_bo_27

theorem boot7_19_bc_34 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 10773 19360) 30 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bc_33 boot7_19_bo_28

theorem boot7_19_b8_5 : bootstrap (caseMinM case7_19) (caseMult case7_19) 8 (case7_19.q+2) 10773 19360 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_bc_34

theorem boot7_19_BL1h1_4 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10773 || (bootBody case7_19) 10773 19360) = true := or_right_true boot7_19_b8_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_BL1h2_35_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 29 10773 19360 968 = true) := ⟨by decide +kernel⟩
theorem boot7_19_BL1h2_35 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 29 10773 19360 968 = true := boot7_19_BL1h2_35_pl.down

theorem boot7_19_BL1_3 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 30 567 968 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_BL1h1_4 boot7_19_BL1h2_35

theorem boot7_19_BL0h1_2 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 567 || (bootQ case7_19) 567 968) = true := or_right_true boot7_19_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_41_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 75411 137940) 10 21 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_41 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 75411 137940) 10 21 = true := boot7_19_bo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_bo_42_pl : PLift (testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 75411 137940) 28 41 = true) := ⟨by decide +kernel⟩
theorem boot7_19_bo_42 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 75411 137940) 28 41 = true := boot7_19_bo_42_pl.down

theorem boot7_19_bc_43 : testOdd (bootStepPred (caseMinM case7_19) (caseMult case7_19) 7 75411 137940) 38 21 = true := testOdd_split_eq (by decide) (by decide) boot7_19_bo_41 boot7_19_bo_42

theorem boot7_19_b8_40 : bootstrap (caseMinM case7_19) (caseMult case7_19) 8 (case7_19.q+2) 75411 137940 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_bc_43

theorem boot7_19_BL1h1_39 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 75411 || (bootBody case7_19) 75411 137940) = true := or_right_true boot7_19_b8_40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_BL1h2_44_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 29 75411 137940 6897 = true) := ⟨by decide +kernel⟩
theorem boot7_19_BL1h2_44 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 29 75411 137940 6897 = true := boot7_19_BL1h2_44_pl.down

theorem boot7_19_BL1_38 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 30 3969 6897 6897 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_BL1h1_39 boot7_19_BL1h2_44

theorem boot7_19_BL0h1_37 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (bootQ case7_19) 3969 6897) = true := or_right_true boot7_19_BL1_38

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_BL1h1_48_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (bootBody case7_19) 527877 968000) = true) := ⟨by decide +kernel⟩
theorem boot7_19_BL1h1_48 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (bootBody case7_19) 527877 968000) = true := boot7_19_BL1h1_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_BL1h2_49_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 29 527877 968000 48400 = true) := ⟨by decide +kernel⟩
theorem boot7_19_BL1h2_49 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 29 527877 968000 48400 = true := boot7_19_BL1h2_49_pl.down

theorem boot7_19_BL1_47 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (bootBody case7_19) 30 27783 48400 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_BL1h1_48 boot7_19_BL1h2_49

theorem boot7_19_BL0h1_46 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 27783 || (bootQ case7_19) 27783 48400) = true := or_right_true boot7_19_BL1_47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_BL0h2_50_pl : PLift (powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (bootQ case7_19) 27 27783 48400 121 = true) := ⟨by decide +kernel⟩
theorem boot7_19_BL0h2_50 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (bootQ case7_19) 27 27783 48400 121 = true := boot7_19_BL0h2_50_pl.down

theorem boot7_19_BL0h2_45 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (bootQ case7_19) 28 3969 6897 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_BL0h1_46 boot7_19_BL0h2_50

theorem boot7_19_BL0h2_36 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (bootQ case7_19) 29 567 968 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_BL0h1_37 boot7_19_BL0h2_45

theorem boot7_19_btop_1 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (bootQ case7_19) 30 81 121 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_BL0h1_2 boot7_19_BL0h2_36

theorem boot7_19 : scanBoot case7_19 = true := boot7_19_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_wo_6_pl : PLift (testOdd (walkStepPred 2 11 2 10773 19360) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_wo_6 : testOdd (walkStepPred 2 11 2 10773 19360) 5 21 = true := gap7_19_2_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_wo_7_pl : PLift (testOdd (walkStepPred 2 11 2 10773 19360) 6 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_wo_7 : testOdd (walkStepPred 2 11 2 10773 19360) 6 31 = true := gap7_19_2_wo_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_wo_8_pl : PLift (testOdd (walkStepPred 2 11 2 10773 19360) 19 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_wo_8 : testOdd (walkStepPred 2 11 2 10773 19360) 19 43 = true := gap7_19_2_wo_8_pl.down

theorem gap7_19_2_wc_9 : testOdd (walkStepPred 2 11 2 10773 19360) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_2_wo_6 gap7_19_2_wo_7

theorem gap7_19_2_wc_10 : testOdd (walkStepPred 2 11 2 10773 19360) 30 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_2_wc_9 gap7_19_2_wo_8

theorem gap7_19_2_w12_5 : walk 2 12 2 (case7_19.q+2) 10773 19360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_2_wc_10

theorem gap7_19_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10773 || (gapBody case7_19 2) 10773 19360) = true := or_right_true (or_right_true gap7_19_2_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_GL1h2_11_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 2) 29 10773 19360 968 = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_GL1h2_11 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 2) 29 10773 19360 968 = true := gap7_19_2_GL1h2_11_pl.down

theorem gap7_19_2_GL1_3 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 2) 30 567 968 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_2_GL1h1_4 gap7_19_2_GL1h2_11

theorem gap7_19_2_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 567 || (gapQ case7_19 2) 567 968) = true := or_right_true gap7_19_2_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_GL0h1_13_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 2) 3969 6897) = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_GL0h1_13 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 2) 3969 6897) = true := gap7_19_2_GL0h1_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_GL1h1_17_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (gapBody case7_19 2) 527877 968000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_GL1h1_17 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (gapBody case7_19 2) 527877 968000) = true := gap7_19_2_GL1h1_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_GL1h2_18_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 2) 29 527877 968000 48400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_GL1h2_18 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 2) 29 527877 968000 48400 = true := gap7_19_2_GL1h2_18_pl.down

theorem gap7_19_2_GL1_16 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 2) 30 27783 48400 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_2_GL1h1_17 gap7_19_2_GL1h2_18

theorem gap7_19_2_GL0h1_15 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 27783 || (gapQ case7_19 2) 27783 48400) = true := or_right_true gap7_19_2_GL1_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_2_GL0h2_19_pl : PLift (powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 2) 27 27783 48400 121 = true) := ⟨by decide +kernel⟩
theorem gap7_19_2_GL0h2_19 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 2) 27 27783 48400 121 = true := gap7_19_2_GL0h2_19_pl.down

theorem gap7_19_2_GL0h2_14 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 2) 28 3969 6897 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_2_GL0h1_15 gap7_19_2_GL0h2_19

theorem gap7_19_2_GL0h2_12 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 2) 29 567 968 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_2_GL0h1_13 gap7_19_2_GL0h2_14

theorem gap7_19_2_gtop_1 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 2) 30 81 121 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_2_GL0h1_2 gap7_19_2_GL0h2_12

theorem gap7_19_2 : scanGap case7_19 2 = true := gap7_19_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_5_1_pl : PLift (scanGap1 case7_19 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_5_1 : scanGap1 case7_19 5 = true := gap7_19_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_5_2_pl : PLift (scanGap2 case7_19 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_5_2 : scanGap2 case7_19 5 = true := gap7_19_5_2_pl.down

theorem gap7_19_5 : scanGap case7_19 5 = true := powers_split gap7_19_5_1 gap7_19_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_6_pl : PLift (testOdd (walkStepPred 6 11 2 10773 19360) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_6 : testOdd (walkStepPred 6 11 2 10773 19360) 1 21 = true := gap7_19_6_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_11_pl : PLift (testOdd (walkStepPred 6 10 1 247779 464640) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_11 : testOdd (walkStepPred 6 10 1 247779 464640) 3 25 = true := gap7_19_6_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_16_pl : PLift (testOdd (walkStepPred 6 9 0 7681149 14868480) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_16 : testOdd (walkStepPred 6 9 0 7681149 14868480) 5 33 = true := gap7_19_6_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_25_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 46815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_25 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 46815 = true := gap7_19_6_wo_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_26_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 49215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_26 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 49215 = true := gap7_19_6_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_27_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 51615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_27 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 51615 = true := gap7_19_6_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_28_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 54015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_28 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 54015 = true := gap7_19_6_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_29_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 56415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_29 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 56415 = true := gap7_19_6_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_30_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 58815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_30 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 58815 = true := gap7_19_6_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_31_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 61215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_31 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 61215 = true := gap7_19_6_wo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_32_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 63615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_32 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 63615 = true := gap7_19_6_wo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_33_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 66015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_33 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 66015 = true := gap7_19_6_wo_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_34_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 68415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_34 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 68415 = true := gap7_19_6_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_35_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 70815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_35 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 70815 = true := gap7_19_6_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_36_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 73215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_36 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 73215 = true := gap7_19_6_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_37_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 75615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_37 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 75615 = true := gap7_19_6_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_38_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 78015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_38 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 78015 = true := gap7_19_6_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_39_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 80415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_39 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 80415 = true := gap7_19_6_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_40_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 82815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_40 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 82815 = true := gap7_19_6_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_41_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 85215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_41 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 85215 = true := gap7_19_6_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_42_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 87615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_42 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 87615 = true := gap7_19_6_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_43_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 90015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_43 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 1200 90015 = true := gap7_19_6_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_44_pl : PLift (testOdd (walkStepPred 6 7 0 34019808921 68038164480) 609 92415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_44 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 609 92415 = true := gap7_19_6_wo_44_pl.down

theorem gap7_19_6_wc_45 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 2400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_25 gap7_19_6_wo_26

theorem gap7_19_6_wc_46 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 3600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_45 gap7_19_6_wo_27

theorem gap7_19_6_wc_47 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 4800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_46 gap7_19_6_wo_28

theorem gap7_19_6_wc_48 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 6000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_47 gap7_19_6_wo_29

theorem gap7_19_6_wc_49 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 7200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_48 gap7_19_6_wo_30

theorem gap7_19_6_wc_50 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 8400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_49 gap7_19_6_wo_31

theorem gap7_19_6_wc_51 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 9600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_50 gap7_19_6_wo_32

theorem gap7_19_6_wc_52 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 10800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_51 gap7_19_6_wo_33

theorem gap7_19_6_wc_53 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 12000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_52 gap7_19_6_wo_34

theorem gap7_19_6_wc_54 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 13200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_53 gap7_19_6_wo_35

theorem gap7_19_6_wc_55 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 14400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_54 gap7_19_6_wo_36

theorem gap7_19_6_wc_56 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 15600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_55 gap7_19_6_wo_37

theorem gap7_19_6_wc_57 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 16800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_56 gap7_19_6_wo_38

theorem gap7_19_6_wc_58 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 18000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_57 gap7_19_6_wo_39

theorem gap7_19_6_wc_59 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 19200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_58 gap7_19_6_wo_40

theorem gap7_19_6_wc_60 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 20400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_59 gap7_19_6_wo_41

theorem gap7_19_6_wc_61 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 21600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_60 gap7_19_6_wo_42

theorem gap7_19_6_wc_62 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 22800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_61 gap7_19_6_wo_43

theorem gap7_19_6_wc_63 : testOdd (walkStepPred 6 7 0 34019808921 68038164480) 23409 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_62 gap7_19_6_wo_44

theorem gap7_19_6_wk_24 : walk 6 8 0 (103+2) 34019808921 68038164480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_63

theorem gap7_19_6_wh1_23 : (Nat.ble ((10^21-1)/103+1) 34019808921 || walk 6 8 0 (103+2) 34019808921 68038164480) = true := or_right_true gap7_19_6_wk_24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_64_pl : PLift (powLoop 103 ((10^21-1)/103+1) (walk 6 8 0 (103+2)) 29 34019808921 68038164480 654213120 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_64 : powLoop 103 ((10^21-1)/103+1) (walk 6 8 0 (103+2)) 29 34019808921 68038164480 654213120 = true := gap7_19_6_wh2_64_pl.down

theorem gap7_19_6_wp103_22 : powLoop 103 ((10^21-1)/103+1) (walk 6 8 0 (103+2)) 30 330289407 654213120 654213120 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_23 gap7_19_6_wh2_64

theorem gap7_19_6_wo_21 : testOdd (walkStepPred 6 8 0 330289407 654213120) 1 103 = true := testOdd_one (or_right_true gap7_19_6_wp103_22)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_65_pl : PLift (testOdd (walkStepPred 6 8 0 330289407 654213120) 156 105 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_65 : testOdd (walkStepPred 6 8 0 330289407 654213120) 156 105 = true := gap7_19_6_wo_65_pl.down

theorem gap7_19_6_wc_66 : testOdd (walkStepPred 6 8 0 330289407 654213120) 157 103 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_21 gap7_19_6_wo_65

theorem gap7_19_6_wk_20 : walk 6 9 0 (43+2) 330289407 654213120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_66

theorem gap7_19_6_wh1_19 : (Nat.ble ((10^21-1)/43+1) 330289407 || walk 6 9 0 (43+2) 330289407 654213120) = true := or_right_true gap7_19_6_wk_20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_67_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 6 9 0 (43+2)) 29 330289407 654213120 14868480 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_67 : powLoop 43 ((10^21-1)/43+1) (walk 6 9 0 (43+2)) 29 330289407 654213120 14868480 = true := gap7_19_6_wh2_67_pl.down

theorem gap7_19_6_wp43_18 : powLoop 43 ((10^21-1)/43+1) (walk 6 9 0 (43+2)) 30 7681149 14868480 14868480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_19 gap7_19_6_wh2_67

theorem gap7_19_6_wo_17 : testOdd (walkStepPred 6 9 0 7681149 14868480) 1 43 = true := testOdd_one (or_right_true gap7_19_6_wp43_18)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_68_pl : PLift (testOdd (walkStepPred 6 9 0 7681149 14868480) 17 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_68 : testOdd (walkStepPred 6 9 0 7681149 14868480) 17 45 = true := gap7_19_6_wo_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_69_pl : PLift (testOdd (walkStepPred 6 9 0 7681149 14868480) 57 79 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_69 : testOdd (walkStepPred 6 9 0 7681149 14868480) 57 79 = true := gap7_19_6_wo_69_pl.down

theorem gap7_19_6_wc_70 : testOdd (walkStepPred 6 9 0 7681149 14868480) 6 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_16 gap7_19_6_wo_17

theorem gap7_19_6_wc_71 : testOdd (walkStepPred 6 9 0 7681149 14868480) 23 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_70 gap7_19_6_wo_68

theorem gap7_19_6_wc_72 : testOdd (walkStepPred 6 9 0 7681149 14868480) 80 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_71 gap7_19_6_wo_69

theorem gap7_19_6_wk_15 : walk 6 10 0 (31+2) 7681149 14868480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_72

theorem gap7_19_6_wh1_14 : (Nat.ble ((10^21-1)/31+1) 7681149 || walk 6 10 0 (31+2) 7681149 14868480) = true := or_right_true gap7_19_6_wk_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_73_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 7681149 14868480 464640 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_73 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 7681149 14868480 464640 = true := gap7_19_6_wh2_73_pl.down

theorem gap7_19_6_wp31_13 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 30 247779 464640 464640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_14 gap7_19_6_wh2_73

theorem gap7_19_6_wo_12 : testOdd (walkStepPred 6 10 1 247779 464640) 1 31 = true := testOdd_one (or_right_true gap7_19_6_wp31_13)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_74_pl : PLift (testOdd (walkStepPred 6 10 1 247779 464640) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_74 : testOdd (walkStepPred 6 10 1 247779 464640) 5 33 = true := gap7_19_6_wo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_75_pl : PLift (testOdd (walkStepPred 6 10 1 247779 464640) 3 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_75 : testOdd (walkStepPred 6 10 1 247779 464640) 3 43 = true := gap7_19_6_wo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_76_pl : PLift (testOdd (walkStepPred 6 10 1 247779 464640) 35 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_76 : testOdd (walkStepPred 6 10 1 247779 464640) 35 49 = true := gap7_19_6_wo_76_pl.down

theorem gap7_19_6_wc_77 : testOdd (walkStepPred 6 10 1 247779 464640) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_11 gap7_19_6_wo_12

theorem gap7_19_6_wc_78 : testOdd (walkStepPred 6 10 1 247779 464640) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_77 gap7_19_6_wo_74

theorem gap7_19_6_wc_79 : testOdd (walkStepPred 6 10 1 247779 464640) 12 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_78 gap7_19_6_wo_75

theorem gap7_19_6_wc_80 : testOdd (walkStepPred 6 10 1 247779 464640) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_79 gap7_19_6_wo_76

theorem gap7_19_6_wk_10 : walk 6 11 1 (23+2) 247779 464640 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_80

theorem gap7_19_6_wh1_9 : (Nat.ble ((10^21-1)/23+1) 247779 || walk 6 11 1 (23+2) 247779 464640) = true := or_right_true gap7_19_6_wk_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_81_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 29 247779 464640 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_81 : powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 29 247779 464640 19360 = true := gap7_19_6_wh2_81_pl.down

theorem gap7_19_6_wp23_8 : powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_9 gap7_19_6_wh2_81

theorem gap7_19_6_wo_7 : testOdd (walkStepPred 6 11 2 10773 19360) 1 23 = true := testOdd_one (or_right_true gap7_19_6_wp23_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_82_pl : PLift (testOdd (walkStepPred 6 11 2 10773 19360) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_82 : testOdd (walkStepPred 6 11 2 10773 19360) 2 25 = true := gap7_19_6_wo_82_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_91_pl : PLift (testOdd (walkStepPred 6 9 0 9684927 18585600) 34 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_91 : testOdd (walkStepPred 6 9 0 9684927 18585600) 34 33 = true := gap7_19_6_wo_91_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_92_pl : PLift (testOdd (walkStepPred 6 9 0 9684927 18585600) 25 101 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_92 : testOdd (walkStepPred 6 9 0 9684927 18585600) 25 101 = true := gap7_19_6_wo_92_pl.down

theorem gap7_19_6_wc_93 : testOdd (walkStepPred 6 9 0 9684927 18585600) 59 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_91 gap7_19_6_wo_92

theorem gap7_19_6_wk_90 : walk 6 10 0 (31+2) 9684927 18585600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_93

theorem gap7_19_6_wh1_89 : (Nat.ble ((10^21-1)/31+1) 9684927 || walk 6 10 0 (31+2) 9684927 18585600) = true := or_right_true gap7_19_6_wk_90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_94_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 9684927 18585600 580800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_94 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 9684927 18585600 580800 = true := gap7_19_6_wh2_94_pl.down

theorem gap7_19_6_wp31_88 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 30 312417 580800 580800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_89 gap7_19_6_wh2_94

theorem gap7_19_6_wo_87 : testOdd (walkStepPred 6 10 1 312417 580800) 1 31 = true := testOdd_one (or_right_true gap7_19_6_wp31_88)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_95_pl : PLift (testOdd (walkStepPred 6 10 1 312417 580800) 13 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_95 : testOdd (walkStepPred 6 10 1 312417 580800) 13 33 = true := gap7_19_6_wo_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_96_pl : PLift (testOdd (walkStepPred 6 10 1 312417 580800) 23 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_96 : testOdd (walkStepPred 6 10 1 312417 580800) 23 59 = true := gap7_19_6_wo_96_pl.down

theorem gap7_19_6_wc_97 : testOdd (walkStepPred 6 10 1 312417 580800) 14 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_87 gap7_19_6_wo_95

theorem gap7_19_6_wc_98 : testOdd (walkStepPred 6 10 1 312417 580800) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_97 gap7_19_6_wo_96

theorem gap7_19_6_wk_86 : walk 6 11 1 (29+2) 312417 580800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_98

theorem gap7_19_6_wh1_85 : (Nat.ble ((10^21-1)/29+1) 312417 || walk 6 11 1 (29+2) 312417 580800) = true := or_right_true gap7_19_6_wk_86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_102_pl : PLift (testOdd (walkStepPred 6 10 1 9060093 16862560) 20 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_102 : testOdd (walkStepPred 6 10 1 9060093 16862560) 20 31 = true := gap7_19_6_wo_102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_103_pl : PLift (testOdd (walkStepPred 6 10 1 9060093 16862560) 17 71 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_103 : testOdd (walkStepPred 6 10 1 9060093 16862560) 17 71 = true := gap7_19_6_wo_103_pl.down

theorem gap7_19_6_wc_104 : testOdd (walkStepPred 6 10 1 9060093 16862560) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_102 gap7_19_6_wo_103

theorem gap7_19_6_wk_101 : walk 6 11 1 (29+2) 9060093 16862560 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_104

theorem gap7_19_6_wh1_100 : (Nat.ble ((10^21-1)/29+1) 9060093 || walk 6 11 1 (29+2) 9060093 16862560) = true := or_right_true gap7_19_6_wk_101

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_105_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 28 9060093 16862560 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_105 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 28 9060093 16862560 19360 = true := gap7_19_6_wh2_105_pl.down

theorem gap7_19_6_wh2_99 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 29 312417 580800 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_100 gap7_19_6_wh2_105

theorem gap7_19_6_wp29_84 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_85 gap7_19_6_wh2_99

theorem gap7_19_6_wo_83 : testOdd (walkStepPred 6 11 2 10773 19360) 1 29 = true := testOdd_one (or_right_true gap7_19_6_wp29_84)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_110_pl : PLift (testOdd (walkStepPred 6 10 1 333963 619520) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_110 : testOdd (walkStepPred 6 10 1 333963 619520) 7 33 = true := gap7_19_6_wo_110_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_111_pl : PLift (testOdd (walkStepPred 6 10 1 333963 619520) 26 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_111 : testOdd (walkStepPred 6 10 1 333963 619520) 26 47 = true := gap7_19_6_wo_111_pl.down

theorem gap7_19_6_wc_112 : testOdd (walkStepPred 6 10 1 333963 619520) 33 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_110 gap7_19_6_wo_111

theorem gap7_19_6_wk_109 : walk 6 11 1 (31+2) 333963 619520 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_112

theorem gap7_19_6_wh1_108 : (Nat.ble ((10^21-1)/31+1) 333963 || walk 6 11 1 (31+2) 333963 619520) = true := or_right_true gap7_19_6_wk_109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_113_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 333963 619520 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_113 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 333963 619520 19360 = true := gap7_19_6_wh2_113_pl.down

theorem gap7_19_6_wp31_107 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_108 gap7_19_6_wh2_113

theorem gap7_19_6_wo_106 : testOdd (walkStepPred 6 11 2 10773 19360) 1 31 = true := testOdd_one (or_right_true gap7_19_6_wp31_107)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_114_pl : PLift (testOdd (walkStepPred 6 11 2 10773 19360) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_114 : testOdd (walkStepPred 6 11 2 10773 19360) 5 33 = true := gap7_19_6_wo_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_115_pl : PLift (testOdd (walkStepPred 6 11 2 10773 19360) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_115 : testOdd (walkStepPred 6 11 2 10773 19360) 2 43 = true := gap7_19_6_wo_115_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_116_pl : PLift (testOdd (walkStepPred 6 11 2 10773 19360) 17 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_116 : testOdd (walkStepPred 6 11 2 10773 19360) 17 47 = true := gap7_19_6_wo_116_pl.down

theorem gap7_19_6_wc_117 : testOdd (walkStepPred 6 11 2 10773 19360) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_6 gap7_19_6_wo_7

theorem gap7_19_6_wc_118 : testOdd (walkStepPred 6 11 2 10773 19360) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_117 gap7_19_6_wo_82

theorem gap7_19_6_wc_119 : testOdd (walkStepPred 6 11 2 10773 19360) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_118 gap7_19_6_wo_83

theorem gap7_19_6_wc_120 : testOdd (walkStepPred 6 11 2 10773 19360) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_119 gap7_19_6_wo_106

theorem gap7_19_6_wc_121 : testOdd (walkStepPred 6 11 2 10773 19360) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_120 gap7_19_6_wo_114

theorem gap7_19_6_wc_122 : testOdd (walkStepPred 6 11 2 10773 19360) 13 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_121 gap7_19_6_wo_115

theorem gap7_19_6_wc_123 : testOdd (walkStepPred 6 11 2 10773 19360) 30 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_122 gap7_19_6_wo_116

theorem gap7_19_6_w12_5 : walk 6 12 2 (case7_19.q+2) 10773 19360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_123

theorem gap7_19_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10773 || (gapBody case7_19 6) 10773 19360) = true := or_right_true (or_right_true gap7_19_6_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_127_pl : PLift (testOdd (walkStepPred 6 11 2 204687 368808) 11 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_127 : testOdd (walkStepPred 6 11 2 204687 368808) 11 21 = true := gap7_19_6_wo_127_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_128_pl : PLift (testOdd (walkStepPred 6 11 2 204687 368808) 23 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_128 : testOdd (walkStepPred 6 11 2 204687 368808) 23 43 = true := gap7_19_6_wo_128_pl.down

theorem gap7_19_6_wc_129 : testOdd (walkStepPred 6 11 2 204687 368808) 34 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_127 gap7_19_6_wo_128

theorem gap7_19_6_w12_126 : walk 6 12 2 (case7_19.q+2) 204687 368808 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_129

theorem gap7_19_6_GL1h1_125 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 204687 || (gapBody case7_19 6) 204687 368808) = true := or_right_true (or_right_true gap7_19_6_w12_126)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_133_pl : PLift (testOdd (walkStepPred 6 11 2 3889053 7008320) 23 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_133 : testOdd (walkStepPred 6 11 2 3889053 7008320) 23 21 = true := gap7_19_6_wo_133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_134_pl : PLift (testOdd (walkStepPred 6 11 2 3889053 7008320) 5 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_134 : testOdd (walkStepPred 6 11 2 3889053 7008320) 5 67 = true := gap7_19_6_wo_134_pl.down

theorem gap7_19_6_wc_135 : testOdd (walkStepPred 6 11 2 3889053 7008320) 28 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_133 gap7_19_6_wo_134

theorem gap7_19_6_w12_132 : walk 6 12 2 (case7_19.q+2) 3889053 7008320 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_135

theorem gap7_19_6_GL1h1_131 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3889053 || (gapBody case7_19 6) 3889053 7008320) = true := or_right_true (or_right_true gap7_19_6_w12_132)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_GL1h2_136_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 27 3889053 7008320 968 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_GL1h2_136 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 27 3889053 7008320 968 = true := gap7_19_6_GL1h2_136_pl.down

theorem gap7_19_6_GL1h2_130 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 28 204687 368808 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL1h1_131 gap7_19_6_GL1h2_136

theorem gap7_19_6_GL1h2_124 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 29 10773 19360 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL1h1_125 gap7_19_6_GL1h2_130

theorem gap7_19_6_GL1_3 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 30 567 968 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL1h1_4 gap7_19_6_GL1h2_124

theorem gap7_19_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 567 || (gapQ case7_19 6) 567 968) = true := or_right_true gap7_19_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_GL0h1_138_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 6) 3969 6897) = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_GL0h1_138 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 6) 3969 6897) = true := gap7_19_6_GL0h1_138_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_144_pl : PLift (testOdd (walkStepPred 6 11 2 527877 968000) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_144 : testOdd (walkStepPred 6 11 2 527877 968000) 1 21 = true := gap7_19_6_wo_144_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_149_pl : PLift (testOdd (walkStepPred 6 10 1 12141171 23232000) 9 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_149 : testOdd (walkStepPred 6 10 1 12141171 23232000) 9 25 = true := gap7_19_6_wo_149_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_150_pl : PLift (testOdd (walkStepPred 6 10 1 12141171 23232000) 15 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_150 : testOdd (walkStepPred 6 10 1 12141171 23232000) 15 43 = true := gap7_19_6_wo_150_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_151_pl : PLift (testOdd (walkStepPred 6 10 1 12141171 23232000) 36 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_151 : testOdd (walkStepPred 6 10 1 12141171 23232000) 36 73 = true := gap7_19_6_wo_151_pl.down

theorem gap7_19_6_wc_152 : testOdd (walkStepPred 6 10 1 12141171 23232000) 24 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_149 gap7_19_6_wo_150

theorem gap7_19_6_wc_153 : testOdd (walkStepPred 6 10 1 12141171 23232000) 60 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_152 gap7_19_6_wo_151

theorem gap7_19_6_wk_148 : walk 6 11 1 (23+2) 12141171 23232000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_153

theorem gap7_19_6_wh1_147 : (Nat.ble ((10^21-1)/23+1) 12141171 || walk 6 11 1 (23+2) 12141171 23232000) = true := or_right_true gap7_19_6_wk_148

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_154_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 29 12141171 23232000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_154 : powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 29 12141171 23232000 968000 = true := gap7_19_6_wh2_154_pl.down

theorem gap7_19_6_wp23_146 : powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_147 gap7_19_6_wh2_154

theorem gap7_19_6_wo_145 : testOdd (walkStepPred 6 11 2 527877 968000) 1 23 = true := testOdd_one (or_right_true gap7_19_6_wp23_146)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_155_pl : PLift (testOdd (walkStepPred 6 11 2 527877 968000) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_155 : testOdd (walkStepPred 6 11 2 527877 968000) 2 25 = true := gap7_19_6_wo_155_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_160_pl : PLift (testOdd (walkStepPred 6 10 1 15308433 29040000) 14 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_160 : testOdd (walkStepPred 6 10 1 15308433 29040000) 14 31 = true := gap7_19_6_wo_160_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_161_pl : PLift (testOdd (walkStepPred 6 10 1 15308433 29040000) 31 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_161 : testOdd (walkStepPred 6 10 1 15308433 29040000) 31 59 = true := gap7_19_6_wo_161_pl.down

theorem gap7_19_6_wc_162 : testOdd (walkStepPred 6 10 1 15308433 29040000) 45 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_160 gap7_19_6_wo_161

theorem gap7_19_6_wk_159 : walk 6 11 1 (29+2) 15308433 29040000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_162

theorem gap7_19_6_wh1_158 : (Nat.ble ((10^21-1)/29+1) 15308433 || walk 6 11 1 (29+2) 15308433 29040000) = true := or_right_true gap7_19_6_wk_159

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wh2_163_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 29 15308433 29040000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wh2_163 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 29 15308433 29040000 968000 = true := gap7_19_6_wh2_163_pl.down

theorem gap7_19_6_wp29_157 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_wh1_158 gap7_19_6_wh2_163

theorem gap7_19_6_wo_156 : testOdd (walkStepPred 6 11 2 527877 968000) 1 29 = true := testOdd_one (or_right_true gap7_19_6_wp29_157)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_164_pl : PLift (testOdd (walkStepPred 6 11 2 527877 968000) 6 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_164 : testOdd (walkStepPred 6 11 2 527877 968000) 6 31 = true := gap7_19_6_wo_164_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_165_pl : PLift (testOdd (walkStepPred 6 11 2 527877 968000) 24 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_165 : testOdd (walkStepPred 6 11 2 527877 968000) 24 43 = true := gap7_19_6_wo_165_pl.down

theorem gap7_19_6_wc_166 : testOdd (walkStepPred 6 11 2 527877 968000) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_144 gap7_19_6_wo_145

theorem gap7_19_6_wc_167 : testOdd (walkStepPred 6 11 2 527877 968000) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_166 gap7_19_6_wo_155

theorem gap7_19_6_wc_168 : testOdd (walkStepPred 6 11 2 527877 968000) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_167 gap7_19_6_wo_156

theorem gap7_19_6_wc_169 : testOdd (walkStepPred 6 11 2 527877 968000) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_168 gap7_19_6_wo_164

theorem gap7_19_6_wc_170 : testOdd (walkStepPred 6 11 2 527877 968000) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wc_169 gap7_19_6_wo_165

theorem gap7_19_6_w12_143 : walk 6 12 2 (case7_19.q+2) 527877 968000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_170

theorem gap7_19_6_GL1h1_142 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (gapBody case7_19 6) 527877 968000) = true := or_right_true (or_right_true gap7_19_6_w12_143)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_GL1h2_171_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 29 527877 968000 48400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_GL1h2_171 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 29 527877 968000 48400 = true := gap7_19_6_GL1h2_171_pl.down

theorem gap7_19_6_GL1_141 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 30 27783 48400 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL1h1_142 gap7_19_6_GL1h2_171

theorem gap7_19_6_GL0h1_140 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 27783 || (gapQ case7_19 6) 27783 48400) = true := or_right_true gap7_19_6_GL1_141

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_177_pl : PLift (testOdd (walkStepPred 6 11 2 3695139 6778420) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_177 : testOdd (walkStepPred 6 11 2 3695139 6778420) 5 21 = true := gap7_19_6_wo_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_wo_178_pl : PLift (testOdd (walkStepPred 6 11 2 3695139 6778420) 30 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_wo_178 : testOdd (walkStepPred 6 11 2 3695139 6778420) 30 31 = true := gap7_19_6_wo_178_pl.down

theorem gap7_19_6_wc_179 : testOdd (walkStepPred 6 11 2 3695139 6778420) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_6_wo_177 gap7_19_6_wo_178

theorem gap7_19_6_w12_176 : walk 6 12 2 (case7_19.q+2) 3695139 6778420 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_6_wc_179

theorem gap7_19_6_GL1h1_175 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3695139 || (gapBody case7_19 6) 3695139 6778420) = true := or_right_true (or_right_true gap7_19_6_w12_176)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_GL1h2_180_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 29 3695139 6778420 338921 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_GL1h2_180 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 29 3695139 6778420 338921 = true := gap7_19_6_GL1h2_180_pl.down

theorem gap7_19_6_GL1_174 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 6) 30 194481 338921 338921 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL1h1_175 gap7_19_6_GL1h2_180

theorem gap7_19_6_GL0h1_173 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 194481 || (gapQ case7_19 6) 194481 338921) = true := or_right_true gap7_19_6_GL1_174

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_6_GL0h2_181_pl : PLift (powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 6) 26 194481 338921 121 = true) := ⟨by decide +kernel⟩
theorem gap7_19_6_GL0h2_181 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 6) 26 194481 338921 121 = true := gap7_19_6_GL0h2_181_pl.down

theorem gap7_19_6_GL0h2_172 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 6) 27 27783 48400 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL0h1_173 gap7_19_6_GL0h2_181

theorem gap7_19_6_GL0h2_139 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 6) 28 3969 6897 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL0h1_140 gap7_19_6_GL0h2_172

theorem gap7_19_6_GL0h2_137 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 6) 29 567 968 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL0h1_138 gap7_19_6_GL0h2_139

theorem gap7_19_6_gtop_1 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 6) 30 81 121 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_6_GL0h1_2 gap7_19_6_GL0h2_137

theorem gap7_19_6 : scanGap case7_19 6 = true := gap7_19_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_6_pl : PLift (testOdd (walkStepPred 14 11 2 10773 19360) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_6 : testOdd (walkStepPred 14 11 2 10773 19360) 1 21 = true := gap7_19_14_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wh1_9_pl : PLift ((Nat.ble ((10^21-1)/23+1) 247779 || walk 14 11 1 (23+2) 247779 464640) = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wh1_9 : (Nat.ble ((10^21-1)/23+1) 247779 || walk 14 11 1 (23+2) 247779 464640) = true := gap7_19_14_wh1_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_13_pl : PLift (testOdd (walkStepPred 14 10 1 5698917 10706080) 18 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_13 : testOdd (walkStepPred 14 10 1 5698917 10706080) 18 25 = true := gap7_19_14_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_14_pl : PLift (testOdd (walkStepPred 14 10 1 5698917 10706080) 29 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_14 : testOdd (walkStepPred 14 10 1 5698917 10706080) 29 61 = true := gap7_19_14_wo_14_pl.down

theorem gap7_19_14_wc_15 : testOdd (walkStepPred 14 10 1 5698917 10706080) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wo_13 gap7_19_14_wo_14

theorem gap7_19_14_wk_12 : walk 14 11 1 (23+2) 5698917 10706080 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_14_wc_15

theorem gap7_19_14_wh1_11 : (Nat.ble ((10^21-1)/23+1) 5698917 || walk 14 11 1 (23+2) 5698917 10706080) = true := or_right_true gap7_19_14_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wh2_16_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 28 5698917 10706080 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wh2_16 : powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 28 5698917 10706080 19360 = true := gap7_19_14_wh2_16_pl.down

theorem gap7_19_14_wh2_10 : powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 29 247779 464640 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_wh1_11 gap7_19_14_wh2_16

theorem gap7_19_14_wp23_8 : powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_wh1_9 gap7_19_14_wh2_10

theorem gap7_19_14_wo_7 : testOdd (walkStepPred 14 11 2 10773 19360) 1 23 = true := testOdd_one (or_right_true gap7_19_14_wp23_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_17_pl : PLift (testOdd (walkStepPred 14 11 2 10773 19360) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_17 : testOdd (walkStepPred 14 11 2 10773 19360) 3 25 = true := gap7_19_14_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_18_pl : PLift (testOdd (walkStepPred 14 11 2 10773 19360) 5 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_18 : testOdd (walkStepPred 14 11 2 10773 19360) 5 31 = true := gap7_19_14_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_19_pl : PLift (testOdd (walkStepPred 14 11 2 10773 19360) 16 41 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_19 : testOdd (walkStepPred 14 11 2 10773 19360) 16 41 = true := gap7_19_14_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_20_pl : PLift (testOdd (walkStepPred 14 11 2 10773 19360) 4 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_20 : testOdd (walkStepPred 14 11 2 10773 19360) 4 73 = true := gap7_19_14_wo_20_pl.down

theorem gap7_19_14_wc_21 : testOdd (walkStepPred 14 11 2 10773 19360) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wo_6 gap7_19_14_wo_7

theorem gap7_19_14_wc_22 : testOdd (walkStepPred 14 11 2 10773 19360) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wc_21 gap7_19_14_wo_17

theorem gap7_19_14_wc_23 : testOdd (walkStepPred 14 11 2 10773 19360) 10 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wc_22 gap7_19_14_wo_18

theorem gap7_19_14_wc_24 : testOdd (walkStepPred 14 11 2 10773 19360) 26 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wc_23 gap7_19_14_wo_19

theorem gap7_19_14_wc_25 : testOdd (walkStepPred 14 11 2 10773 19360) 30 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wc_24 gap7_19_14_wo_20

theorem gap7_19_14_w12_5 : walk 14 12 2 (case7_19.q+2) 10773 19360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_14_wc_25

theorem gap7_19_14_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10773 || (gapBody case7_19 14) 10773 19360) = true := or_right_true (or_right_true gap7_19_14_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_GL1h2_26_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 14) 29 10773 19360 968 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_GL1h2_26 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 14) 29 10773 19360 968 = true := gap7_19_14_GL1h2_26_pl.down

theorem gap7_19_14_GL1_3 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 14) 30 567 968 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_GL1h1_4 gap7_19_14_GL1h2_26

theorem gap7_19_14_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 567 || (gapQ case7_19 14) 567 968) = true := or_right_true gap7_19_14_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_GL0h1_28_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 14) 3969 6897) = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_GL0h1_28 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 14) 3969 6897) = true := gap7_19_14_GL0h1_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_34_pl : PLift (testOdd (walkStepPred 14 11 2 527877 968000) 14 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_34 : testOdd (walkStepPred 14 11 2 527877 968000) 14 21 = true := gap7_19_14_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_wo_35_pl : PLift (testOdd (walkStepPred 14 11 2 527877 968000) 21 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_wo_35 : testOdd (walkStepPred 14 11 2 527877 968000) 21 49 = true := gap7_19_14_wo_35_pl.down

theorem gap7_19_14_wc_36 : testOdd (walkStepPred 14 11 2 527877 968000) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_14_wo_34 gap7_19_14_wo_35

theorem gap7_19_14_w12_33 : walk 14 12 2 (case7_19.q+2) 527877 968000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_14_wc_36

theorem gap7_19_14_GL1h1_32 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (gapBody case7_19 14) 527877 968000) = true := or_right_true (or_right_true gap7_19_14_w12_33)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_GL1h2_37_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 14) 29 527877 968000 48400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_GL1h2_37 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 14) 29 527877 968000 48400 = true := gap7_19_14_GL1h2_37_pl.down

theorem gap7_19_14_GL1_31 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 14) 30 27783 48400 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_GL1h1_32 gap7_19_14_GL1h2_37

theorem gap7_19_14_GL0h1_30 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 27783 || (gapQ case7_19 14) 27783 48400) = true := or_right_true gap7_19_14_GL1_31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_14_GL0h2_38_pl : PLift (powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 14) 27 27783 48400 121 = true) := ⟨by decide +kernel⟩
theorem gap7_19_14_GL0h2_38 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 14) 27 27783 48400 121 = true := gap7_19_14_GL0h2_38_pl.down

theorem gap7_19_14_GL0h2_29 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 14) 28 3969 6897 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_GL0h1_30 gap7_19_14_GL0h2_38

theorem gap7_19_14_GL0h2_27 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 14) 29 567 968 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_GL0h1_28 gap7_19_14_GL0h2_29

theorem gap7_19_14_gtop_1 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 14) 30 81 121 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_14_GL0h1_2 gap7_19_14_GL0h2_27

theorem gap7_19_14 : scanGap case7_19 14 = true := gap7_19_14_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_15_1_pl : PLift (scanGap1 case7_19 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_15_1 : scanGap1 case7_19 15 = true := gap7_19_15_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_15_2_pl : PLift (scanGap2 case7_19 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_15_2 : scanGap2 case7_19 15 = true := gap7_19_15_2_pl.down

theorem gap7_19_15 : scanGap case7_19 15 = true := powers_split gap7_19_15_1 gap7_19_15_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_6_pl : PLift (testOdd (walkStepPred 18 11 2 10773 19360) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_6 : testOdd (walkStepPred 18 11 2 10773 19360) 1 21 = true := gap7_19_18_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_11_pl : PLift (testOdd (walkStepPred 18 10 1 247779 464640) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_11 : testOdd (walkStepPred 18 10 1 247779 464640) 2 25 = true := gap7_19_18_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_16_pl : PLift (testOdd (walkStepPred 18 9 0 7185591 13939200) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_16 : testOdd (walkStepPred 18 9 0 7185591 13939200) 7 33 = true := gap7_19_18_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_17_pl : PLift (testOdd (walkStepPred 18 9 0 7185591 13939200) 7 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_17 : testOdd (walkStepPred 18 9 0 7185591 13939200) 7 47 = true := gap7_19_18_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_18_pl : PLift (testOdd (walkStepPred 18 9 0 7185591 13939200) 3 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_18 : testOdd (walkStepPred 18 9 0 7185591 13939200) 3 61 = true := gap7_19_18_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_19_pl : PLift (testOdd (walkStepPred 18 9 0 7185591 13939200) 6 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_19 : testOdd (walkStepPred 18 9 0 7185591 13939200) 6 67 = true := gap7_19_18_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_20_pl : PLift (testOdd (walkStepPred 18 9 0 7185591 13939200) 63 79 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_20 : testOdd (walkStepPred 18 9 0 7185591 13939200) 63 79 = true := gap7_19_18_wo_20_pl.down

theorem gap7_19_18_wc_21 : testOdd (walkStepPred 18 9 0 7185591 13939200) 14 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_16 gap7_19_18_wo_17

theorem gap7_19_18_wc_22 : testOdd (walkStepPred 18 9 0 7185591 13939200) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_21 gap7_19_18_wo_18

theorem gap7_19_18_wc_23 : testOdd (walkStepPred 18 9 0 7185591 13939200) 23 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_22 gap7_19_18_wo_19

theorem gap7_19_18_wc_24 : testOdd (walkStepPred 18 9 0 7185591 13939200) 86 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_23 gap7_19_18_wo_20

theorem gap7_19_18_wk_15 : walk 18 10 0 (29+2) 7185591 13939200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_24

theorem gap7_19_18_wh1_14 : (Nat.ble ((10^21-1)/29+1) 7185591 || walk 18 10 0 (29+2) 7185591 13939200) = true := or_right_true gap7_19_18_wk_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_25_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 10 0 (29+2)) 29 7185591 13939200 464640 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_25 : powLoop 29 ((10^21-1)/29+1) (walk 18 10 0 (29+2)) 29 7185591 13939200 464640 = true := gap7_19_18_wh2_25_pl.down

theorem gap7_19_18_wp29_13 : powLoop 29 ((10^21-1)/29+1) (walk 18 10 0 (29+2)) 30 247779 464640 464640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_14 gap7_19_18_wh2_25

theorem gap7_19_18_wo_12 : testOdd (walkStepPred 18 10 1 247779 464640) 1 29 = true := testOdd_one (or_right_true gap7_19_18_wp29_13)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_30_pl : PLift (testOdd (walkStepPred 18 9 0 7681149 14868480) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_30 : testOdd (walkStepPred 18 9 0 7681149 14868480) 5 33 = true := gap7_19_18_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_39_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 46815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_39 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 46815 = true := gap7_19_18_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_40_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 49215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_40 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 49215 = true := gap7_19_18_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_41_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 51615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_41 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 51615 = true := gap7_19_18_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_42_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 54015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_42 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 54015 = true := gap7_19_18_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_43_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 56415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_43 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 56415 = true := gap7_19_18_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_44_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 58815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_44 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 58815 = true := gap7_19_18_wo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_45_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 61215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_45 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 61215 = true := gap7_19_18_wo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_46_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 63615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_46 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 63615 = true := gap7_19_18_wo_46_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_47_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 66015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_47 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 66015 = true := gap7_19_18_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_48_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 68415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_48 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 68415 = true := gap7_19_18_wo_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_49_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 70815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_49 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 70815 = true := gap7_19_18_wo_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_50_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 73215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_50 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 73215 = true := gap7_19_18_wo_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_51_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 75615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_51 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 75615 = true := gap7_19_18_wo_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_52_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 78015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_52 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 78015 = true := gap7_19_18_wo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_53_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 80415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_53 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 80415 = true := gap7_19_18_wo_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_54_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 82815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_54 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 82815 = true := gap7_19_18_wo_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_55_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 85215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_55 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 85215 = true := gap7_19_18_wo_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_56_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 87615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_56 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 87615 = true := gap7_19_18_wo_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_57_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 90015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_57 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 1200 90015 = true := gap7_19_18_wo_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_58_pl : PLift (testOdd (walkStepPred 18 7 0 34019808921 68038164480) 609 92415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_58 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 609 92415 = true := gap7_19_18_wo_58_pl.down

theorem gap7_19_18_wc_59 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 2400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_39 gap7_19_18_wo_40

theorem gap7_19_18_wc_60 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 3600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_59 gap7_19_18_wo_41

theorem gap7_19_18_wc_61 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 4800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_60 gap7_19_18_wo_42

theorem gap7_19_18_wc_62 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 6000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_61 gap7_19_18_wo_43

theorem gap7_19_18_wc_63 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 7200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_62 gap7_19_18_wo_44

theorem gap7_19_18_wc_64 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 8400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_63 gap7_19_18_wo_45

theorem gap7_19_18_wc_65 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 9600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_64 gap7_19_18_wo_46

theorem gap7_19_18_wc_66 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 10800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_65 gap7_19_18_wo_47

theorem gap7_19_18_wc_67 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 12000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_66 gap7_19_18_wo_48

theorem gap7_19_18_wc_68 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 13200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_67 gap7_19_18_wo_49

theorem gap7_19_18_wc_69 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 14400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_68 gap7_19_18_wo_50

theorem gap7_19_18_wc_70 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 15600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_69 gap7_19_18_wo_51

theorem gap7_19_18_wc_71 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 16800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_70 gap7_19_18_wo_52

theorem gap7_19_18_wc_72 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 18000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_71 gap7_19_18_wo_53

theorem gap7_19_18_wc_73 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 19200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_72 gap7_19_18_wo_54

theorem gap7_19_18_wc_74 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 20400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_73 gap7_19_18_wo_55

theorem gap7_19_18_wc_75 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 21600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_74 gap7_19_18_wo_56

theorem gap7_19_18_wc_76 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 22800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_75 gap7_19_18_wo_57

theorem gap7_19_18_wc_77 : testOdd (walkStepPred 18 7 0 34019808921 68038164480) 23409 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_76 gap7_19_18_wo_58

theorem gap7_19_18_wk_38 : walk 18 8 0 (103+2) 34019808921 68038164480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_77

theorem gap7_19_18_wh1_37 : (Nat.ble ((10^21-1)/103+1) 34019808921 || walk 18 8 0 (103+2) 34019808921 68038164480) = true := or_right_true gap7_19_18_wk_38

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_78_pl : PLift (powLoop 103 ((10^21-1)/103+1) (walk 18 8 0 (103+2)) 29 34019808921 68038164480 654213120 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_78 : powLoop 103 ((10^21-1)/103+1) (walk 18 8 0 (103+2)) 29 34019808921 68038164480 654213120 = true := gap7_19_18_wh2_78_pl.down

theorem gap7_19_18_wp103_36 : powLoop 103 ((10^21-1)/103+1) (walk 18 8 0 (103+2)) 30 330289407 654213120 654213120 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_37 gap7_19_18_wh2_78

theorem gap7_19_18_wo_35 : testOdd (walkStepPred 18 8 0 330289407 654213120) 1 103 = true := testOdd_one (or_right_true gap7_19_18_wp103_36)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_79_pl : PLift (testOdd (walkStepPred 18 8 0 330289407 654213120) 156 105 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_79 : testOdd (walkStepPred 18 8 0 330289407 654213120) 156 105 = true := gap7_19_18_wo_79_pl.down

theorem gap7_19_18_wc_80 : testOdd (walkStepPred 18 8 0 330289407 654213120) 157 103 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_35 gap7_19_18_wo_79

theorem gap7_19_18_wk_34 : walk 18 9 0 (43+2) 330289407 654213120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_80

theorem gap7_19_18_wh1_33 : (Nat.ble ((10^21-1)/43+1) 330289407 || walk 18 9 0 (43+2) 330289407 654213120) = true := or_right_true gap7_19_18_wk_34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_81_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 9 0 (43+2)) 29 330289407 654213120 14868480 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_81 : powLoop 43 ((10^21-1)/43+1) (walk 18 9 0 (43+2)) 29 330289407 654213120 14868480 = true := gap7_19_18_wh2_81_pl.down

theorem gap7_19_18_wp43_32 : powLoop 43 ((10^21-1)/43+1) (walk 18 9 0 (43+2)) 30 7681149 14868480 14868480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_33 gap7_19_18_wh2_81

theorem gap7_19_18_wo_31 : testOdd (walkStepPred 18 9 0 7681149 14868480) 1 43 = true := testOdd_one (or_right_true gap7_19_18_wp43_32)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_82_pl : PLift (testOdd (walkStepPred 18 9 0 7681149 14868480) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_82 : testOdd (walkStepPred 18 9 0 7681149 14868480) 2 45 = true := gap7_19_18_wo_82_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_83_pl : PLift (testOdd (walkStepPred 18 9 0 7681149 14868480) 5 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_83 : testOdd (walkStepPred 18 9 0 7681149 14868480) 5 49 = true := gap7_19_18_wo_83_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_84_pl : PLift (testOdd (walkStepPred 18 9 0 7681149 14868480) 4 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_84 : testOdd (walkStepPred 18 9 0 7681149 14868480) 4 59 = true := gap7_19_18_wo_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_85_pl : PLift (testOdd (walkStepPred 18 9 0 7681149 14868480) 18 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_85 : testOdd (walkStepPred 18 9 0 7681149 14868480) 18 67 = true := gap7_19_18_wo_85_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_86_pl : PLift (testOdd (walkStepPred 18 9 0 7681149 14868480) 45 103 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_86 : testOdd (walkStepPred 18 9 0 7681149 14868480) 45 103 = true := gap7_19_18_wo_86_pl.down

theorem gap7_19_18_wc_87 : testOdd (walkStepPred 18 9 0 7681149 14868480) 6 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_30 gap7_19_18_wo_31

theorem gap7_19_18_wc_88 : testOdd (walkStepPred 18 9 0 7681149 14868480) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_87 gap7_19_18_wo_82

theorem gap7_19_18_wc_89 : testOdd (walkStepPred 18 9 0 7681149 14868480) 13 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_88 gap7_19_18_wo_83

theorem gap7_19_18_wc_90 : testOdd (walkStepPred 18 9 0 7681149 14868480) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_89 gap7_19_18_wo_84

theorem gap7_19_18_wc_91 : testOdd (walkStepPred 18 9 0 7681149 14868480) 35 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_90 gap7_19_18_wo_85

theorem gap7_19_18_wc_92 : testOdd (walkStepPred 18 9 0 7681149 14868480) 80 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_91 gap7_19_18_wo_86

theorem gap7_19_18_wk_29 : walk 18 10 0 (31+2) 7681149 14868480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_92

theorem gap7_19_18_wh1_28 : (Nat.ble ((10^21-1)/31+1) 7681149 || walk 18 10 0 (31+2) 7681149 14868480) = true := or_right_true gap7_19_18_wk_29

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_93_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 7681149 14868480 464640 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_93 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 7681149 14868480 464640 = true := gap7_19_18_wh2_93_pl.down

theorem gap7_19_18_wp31_27 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 247779 464640 464640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_28 gap7_19_18_wh2_93

theorem gap7_19_18_wo_26 : testOdd (walkStepPred 18 10 1 247779 464640) 1 31 = true := testOdd_one (or_right_true gap7_19_18_wp31_27)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_94_pl : PLift (testOdd (walkStepPred 18 10 1 247779 464640) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_94 : testOdd (walkStepPred 18 10 1 247779 464640) 5 33 = true := gap7_19_18_wo_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_99_pl : PLift (testOdd (walkStepPred 18 9 0 10654497 20444160) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_99 : testOdd (walkStepPred 18 9 0 10654497 20444160) 2 45 = true := gap7_19_18_wo_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_100_pl : PLift (testOdd (walkStepPred 18 9 0 10654497 20444160) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_100 : testOdd (walkStepPred 18 9 0 10654497 20444160) 9 49 = true := gap7_19_18_wo_100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_101_pl : PLift (testOdd (walkStepPred 18 9 0 10654497 20444160) 42 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_101 : testOdd (walkStepPred 18 9 0 10654497 20444160) 42 67 = true := gap7_19_18_wo_101_pl.down

theorem gap7_19_18_wc_102 : testOdd (walkStepPred 18 9 0 10654497 20444160) 11 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_99 gap7_19_18_wo_100

theorem gap7_19_18_wc_103 : testOdd (walkStepPred 18 9 0 10654497 20444160) 53 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_102 gap7_19_18_wo_101

theorem gap7_19_18_wk_98 : walk 18 10 0 (43+2) 10654497 20444160 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_103

theorem gap7_19_18_wh1_97 : (Nat.ble ((10^21-1)/43+1) 10654497 || walk 18 10 0 (43+2) 10654497 20444160) = true := or_right_true gap7_19_18_wk_98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_104_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 10654497 20444160 464640 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_104 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 10654497 20444160 464640 = true := gap7_19_18_wh2_104_pl.down

theorem gap7_19_18_wp43_96 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 30 247779 464640 464640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_97 gap7_19_18_wh2_104

theorem gap7_19_18_wo_95 : testOdd (walkStepPred 18 10 1 247779 464640) 1 43 = true := testOdd_one (or_right_true gap7_19_18_wp43_96)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_105_pl : PLift (testOdd (walkStepPred 18 10 1 247779 464640) 1 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_105 : testOdd (walkStepPred 18 10 1 247779 464640) 1 45 = true := gap7_19_18_wo_105_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_110_pl : PLift (testOdd (walkStepPred 18 9 0 11645613 22302720) 20 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_110 : testOdd (walkStepPred 18 9 0 11645613 22302720) 20 49 = true := gap7_19_18_wo_110_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_111_pl : PLift (testOdd (walkStepPred 18 9 0 11645613 22302720) 28 89 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_111 : testOdd (walkStepPred 18 9 0 11645613 22302720) 28 89 = true := gap7_19_18_wo_111_pl.down

theorem gap7_19_18_wc_112 : testOdd (walkStepPred 18 9 0 11645613 22302720) 48 49 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_110 gap7_19_18_wo_111

theorem gap7_19_18_wk_109 : walk 18 10 0 (47+2) 11645613 22302720 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_112

theorem gap7_19_18_wh1_108 : (Nat.ble ((10^21-1)/47+1) 11645613 || walk 18 10 0 (47+2) 11645613 22302720) = true := or_right_true gap7_19_18_wk_109

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_113_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 18 10 0 (47+2)) 29 11645613 22302720 464640 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_113 : powLoop 47 ((10^21-1)/47+1) (walk 18 10 0 (47+2)) 29 11645613 22302720 464640 = true := gap7_19_18_wh2_113_pl.down

theorem gap7_19_18_wp47_107 : powLoop 47 ((10^21-1)/47+1) (walk 18 10 0 (47+2)) 30 247779 464640 464640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_108 gap7_19_18_wh2_113

theorem gap7_19_18_wo_106 : testOdd (walkStepPred 18 10 1 247779 464640) 1 47 = true := testOdd_one (or_right_true gap7_19_18_wp47_107)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_114_pl : PLift (testOdd (walkStepPred 18 10 1 247779 464640) 5 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_114 : testOdd (walkStepPred 18 10 1 247779 464640) 5 49 = true := gap7_19_18_wo_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_115_pl : PLift (testOdd (walkStepPred 18 10 1 247779 464640) 30 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_115 : testOdd (walkStepPred 18 10 1 247779 464640) 30 59 = true := gap7_19_18_wo_115_pl.down

theorem gap7_19_18_wc_116 : testOdd (walkStepPred 18 10 1 247779 464640) 3 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_11 gap7_19_18_wo_12

theorem gap7_19_18_wc_117 : testOdd (walkStepPred 18 10 1 247779 464640) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_116 gap7_19_18_wo_26

theorem gap7_19_18_wc_118 : testOdd (walkStepPred 18 10 1 247779 464640) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_117 gap7_19_18_wo_94

theorem gap7_19_18_wc_119 : testOdd (walkStepPred 18 10 1 247779 464640) 10 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_118 gap7_19_18_wo_95

theorem gap7_19_18_wc_120 : testOdd (walkStepPred 18 10 1 247779 464640) 11 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_119 gap7_19_18_wo_105

theorem gap7_19_18_wc_121 : testOdd (walkStepPred 18 10 1 247779 464640) 12 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_120 gap7_19_18_wo_106

theorem gap7_19_18_wc_122 : testOdd (walkStepPred 18 10 1 247779 464640) 17 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_121 gap7_19_18_wo_114

theorem gap7_19_18_wc_123 : testOdd (walkStepPred 18 10 1 247779 464640) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_122 gap7_19_18_wo_115

theorem gap7_19_18_wk_10 : walk 18 11 1 (23+2) 247779 464640 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_123

theorem gap7_19_18_wh1_9 : (Nat.ble ((10^21-1)/23+1) 247779 || walk 18 11 1 (23+2) 247779 464640) = true := or_right_true gap7_19_18_wk_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_124_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 247779 464640 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_124 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 247779 464640 19360 = true := gap7_19_18_wh2_124_pl.down

theorem gap7_19_18_wp23_8 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_9 gap7_19_18_wh2_124

theorem gap7_19_18_wo_7 : testOdd (walkStepPred 18 11 2 10773 19360) 1 23 = true := testOdd_one (or_right_true gap7_19_18_wp23_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_125_pl : PLift (testOdd (walkStepPred 18 11 2 10773 19360) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_125 : testOdd (walkStepPred 18 11 2 10773 19360) 2 25 = true := gap7_19_18_wo_125_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_134_pl : PLift (testOdd (walkStepPred 18 9 0 9684927 18585600) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_134 : testOdd (walkStepPred 18 9 0 9684927 18585600) 7 33 = true := gap7_19_18_wo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_139_pl : PLift (testOdd (walkStepPred 18 8 0 455191569 892108800) 39 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_139 : testOdd (walkStepPred 18 8 0 455191569 892108800) 39 49 = true := gap7_19_18_wo_139_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_140_pl : PLift (testOdd (walkStepPred 18 8 0 455191569 892108800) 62 127 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_140 : testOdd (walkStepPred 18 8 0 455191569 892108800) 62 127 = true := gap7_19_18_wo_140_pl.down

theorem gap7_19_18_wc_141 : testOdd (walkStepPred 18 8 0 455191569 892108800) 101 49 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_139 gap7_19_18_wo_140

theorem gap7_19_18_wk_138 : walk 18 9 0 (47+2) 455191569 892108800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_141

theorem gap7_19_18_wh1_137 : (Nat.ble ((10^21-1)/47+1) 455191569 || walk 18 9 0 (47+2) 455191569 892108800) = true := or_right_true gap7_19_18_wk_138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_142_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 18 9 0 (47+2)) 29 455191569 892108800 18585600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_142 : powLoop 47 ((10^21-1)/47+1) (walk 18 9 0 (47+2)) 29 455191569 892108800 18585600 = true := gap7_19_18_wh2_142_pl.down

theorem gap7_19_18_wp47_136 : powLoop 47 ((10^21-1)/47+1) (walk 18 9 0 (47+2)) 30 9684927 18585600 18585600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_137 gap7_19_18_wh2_142

theorem gap7_19_18_wo_135 : testOdd (walkStepPred 18 9 0 9684927 18585600) 1 47 = true := testOdd_one (or_right_true gap7_19_18_wp47_136)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_143_pl : PLift (testOdd (walkStepPred 18 9 0 9684927 18585600) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_143 : testOdd (walkStepPred 18 9 0 9684927 18585600) 9 49 = true := gap7_19_18_wo_143_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_144_pl : PLift (testOdd (walkStepPred 18 9 0 9684927 18585600) 42 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_144 : testOdd (walkStepPred 18 9 0 9684927 18585600) 42 67 = true := gap7_19_18_wo_144_pl.down

theorem gap7_19_18_wc_145 : testOdd (walkStepPred 18 9 0 9684927 18585600) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_134 gap7_19_18_wo_135

theorem gap7_19_18_wc_146 : testOdd (walkStepPred 18 9 0 9684927 18585600) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_145 gap7_19_18_wo_143

theorem gap7_19_18_wc_147 : testOdd (walkStepPred 18 9 0 9684927 18585600) 59 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_146 gap7_19_18_wo_144

theorem gap7_19_18_wk_133 : walk 18 10 0 (31+2) 9684927 18585600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_147

theorem gap7_19_18_wh1_132 : (Nat.ble ((10^21-1)/31+1) 9684927 || walk 18 10 0 (31+2) 9684927 18585600) = true := or_right_true gap7_19_18_wk_133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_148_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 9684927 18585600 580800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_148 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 9684927 18585600 580800 = true := gap7_19_18_wh2_148_pl.down

theorem gap7_19_18_wp31_131 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 312417 580800 580800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_132 gap7_19_18_wh2_148

theorem gap7_19_18_wo_130 : testOdd (walkStepPred 18 10 1 312417 580800) 1 31 = true := testOdd_one (or_right_true gap7_19_18_wp31_131)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_149_pl : PLift (testOdd (walkStepPred 18 10 1 312417 580800) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_149 : testOdd (walkStepPred 18 10 1 312417 580800) 5 33 = true := gap7_19_18_wo_149_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_154_pl : PLift (testOdd (walkStepPred 18 9 0 13433931 25555200) 14 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_154 : testOdd (walkStepPred 18 9 0 13433931 25555200) 14 45 = true := gap7_19_18_wo_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_155_pl : PLift (testOdd (walkStepPred 18 9 0 13433931 25555200) 27 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_155 : testOdd (walkStepPred 18 9 0 13433931 25555200) 27 73 = true := gap7_19_18_wo_155_pl.down

theorem gap7_19_18_wc_156 : testOdd (walkStepPred 18 9 0 13433931 25555200) 41 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_154 gap7_19_18_wo_155

theorem gap7_19_18_wk_153 : walk 18 10 0 (43+2) 13433931 25555200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_156

theorem gap7_19_18_wh1_152 : (Nat.ble ((10^21-1)/43+1) 13433931 || walk 18 10 0 (43+2) 13433931 25555200) = true := or_right_true gap7_19_18_wk_153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_157_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 13433931 25555200 580800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_157 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 13433931 25555200 580800 = true := gap7_19_18_wh2_157_pl.down

theorem gap7_19_18_wp43_151 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 30 312417 580800 580800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_152 gap7_19_18_wh2_157

theorem gap7_19_18_wo_150 : testOdd (walkStepPred 18 10 1 312417 580800) 1 43 = true := testOdd_one (or_right_true gap7_19_18_wp43_151)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_158_pl : PLift (testOdd (walkStepPred 18 10 1 312417 580800) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_158 : testOdd (walkStepPred 18 10 1 312417 580800) 2 45 = true := gap7_19_18_wo_158_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_159_pl : PLift (testOdd (walkStepPred 18 10 1 312417 580800) 12 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_159 : testOdd (walkStepPred 18 10 1 312417 580800) 12 49 = true := gap7_19_18_wo_159_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_160_pl : PLift (testOdd (walkStepPred 18 10 1 312417 580800) 16 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_160 : testOdd (walkStepPred 18 10 1 312417 580800) 16 73 = true := gap7_19_18_wo_160_pl.down

theorem gap7_19_18_wc_161 : testOdd (walkStepPred 18 10 1 312417 580800) 6 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_130 gap7_19_18_wo_149

theorem gap7_19_18_wc_162 : testOdd (walkStepPred 18 10 1 312417 580800) 7 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_161 gap7_19_18_wo_150

theorem gap7_19_18_wc_163 : testOdd (walkStepPred 18 10 1 312417 580800) 9 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_162 gap7_19_18_wo_158

theorem gap7_19_18_wc_164 : testOdd (walkStepPred 18 10 1 312417 580800) 21 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_163 gap7_19_18_wo_159

theorem gap7_19_18_wc_165 : testOdd (walkStepPred 18 10 1 312417 580800) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_164 gap7_19_18_wo_160

theorem gap7_19_18_wk_129 : walk 18 11 1 (29+2) 312417 580800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_165

theorem gap7_19_18_wh1_128 : (Nat.ble ((10^21-1)/29+1) 312417 || walk 18 11 1 (29+2) 312417 580800) = true := or_right_true gap7_19_18_wk_129

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_169_pl : PLift (testOdd (walkStepPred 18 10 1 9060093 16862560) 14 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_169 : testOdd (walkStepPred 18 10 1 9060093 16862560) 14 31 = true := gap7_19_18_wo_169_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_170_pl : PLift (testOdd (walkStepPred 18 10 1 9060093 16862560) 23 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_170 : testOdd (walkStepPred 18 10 1 9060093 16862560) 23 59 = true := gap7_19_18_wo_170_pl.down

theorem gap7_19_18_wc_171 : testOdd (walkStepPred 18 10 1 9060093 16862560) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_169 gap7_19_18_wo_170

theorem gap7_19_18_wk_168 : walk 18 11 1 (29+2) 9060093 16862560 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_171

theorem gap7_19_18_wh1_167 : (Nat.ble ((10^21-1)/29+1) 9060093 || walk 18 11 1 (29+2) 9060093 16862560) = true := or_right_true gap7_19_18_wk_168

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_172_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 28 9060093 16862560 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_172 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 28 9060093 16862560 19360 = true := gap7_19_18_wh2_172_pl.down

theorem gap7_19_18_wh2_166 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 312417 580800 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_167 gap7_19_18_wh2_172

theorem gap7_19_18_wp29_127 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_128 gap7_19_18_wh2_166

theorem gap7_19_18_wo_126 : testOdd (walkStepPred 18 11 2 10773 19360) 1 29 = true := testOdd_one (or_right_true gap7_19_18_wp29_127)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_177_pl : PLift (testOdd (walkStepPred 18 10 1 333963 619520) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_177 : testOdd (walkStepPred 18 10 1 333963 619520) 5 33 = true := gap7_19_18_wo_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_178_pl : PLift (testOdd (walkStepPred 18 10 1 333963 619520) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_178 : testOdd (walkStepPred 18 10 1 333963 619520) 2 43 = true := gap7_19_18_wo_178_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_179_pl : PLift (testOdd (walkStepPred 18 10 1 333963 619520) 7 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_179 : testOdd (walkStepPred 18 10 1 333963 619520) 7 47 = true := gap7_19_18_wo_179_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_180_pl : PLift (testOdd (walkStepPred 18 10 1 333963 619520) 19 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_180 : testOdd (walkStepPred 18 10 1 333963 619520) 19 61 = true := gap7_19_18_wo_180_pl.down

theorem gap7_19_18_wc_181 : testOdd (walkStepPred 18 10 1 333963 619520) 7 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_177 gap7_19_18_wo_178

theorem gap7_19_18_wc_182 : testOdd (walkStepPred 18 10 1 333963 619520) 14 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_181 gap7_19_18_wo_179

theorem gap7_19_18_wc_183 : testOdd (walkStepPred 18 10 1 333963 619520) 33 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_182 gap7_19_18_wo_180

theorem gap7_19_18_wk_176 : walk 18 11 1 (31+2) 333963 619520 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_183

theorem gap7_19_18_wh1_175 : (Nat.ble ((10^21-1)/31+1) 333963 || walk 18 11 1 (31+2) 333963 619520) = true := or_right_true gap7_19_18_wk_176

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_184_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 333963 619520 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_184 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 333963 619520 19360 = true := gap7_19_18_wh2_184_pl.down

theorem gap7_19_18_wp31_174 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_175 gap7_19_18_wh2_184

theorem gap7_19_18_wo_173 : testOdd (walkStepPred 18 11 2 10773 19360) 1 31 = true := testOdd_one (or_right_true gap7_19_18_wp31_174)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_185_pl : PLift (testOdd (walkStepPred 18 11 2 10773 19360) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_185 : testOdd (walkStepPred 18 11 2 10773 19360) 5 33 = true := gap7_19_18_wo_185_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh1_188_pl : PLift ((Nat.ble ((10^21-1)/43+1) 463239 || walk 18 11 1 (43+2) 463239 851840) = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh1_188 : (Nat.ble ((10^21-1)/43+1) 463239 || walk 18 11 1 (43+2) 463239 851840) = true := gap7_19_18_wh1_188_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_189_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 11 1 (43+2)) 29 463239 851840 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_189 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 1 (43+2)) 29 463239 851840 19360 = true := gap7_19_18_wh2_189_pl.down

theorem gap7_19_18_wp43_187 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 1 (43+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_188 gap7_19_18_wh2_189

theorem gap7_19_18_wo_186 : testOdd (walkStepPred 18 11 2 10773 19360) 1 43 = true := testOdd_one (or_right_true gap7_19_18_wp43_187)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_190_pl : PLift (testOdd (walkStepPred 18 11 2 10773 19360) 8 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_190 : testOdd (walkStepPred 18 11 2 10773 19360) 8 45 = true := gap7_19_18_wo_190_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_191_pl : PLift (testOdd (walkStepPred 18 11 2 10773 19360) 10 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_191 : testOdd (walkStepPred 18 11 2 10773 19360) 10 61 = true := gap7_19_18_wo_191_pl.down

theorem gap7_19_18_wc_192 : testOdd (walkStepPred 18 11 2 10773 19360) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_6 gap7_19_18_wo_7

theorem gap7_19_18_wc_193 : testOdd (walkStepPred 18 11 2 10773 19360) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_192 gap7_19_18_wo_125

theorem gap7_19_18_wc_194 : testOdd (walkStepPred 18 11 2 10773 19360) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_193 gap7_19_18_wo_126

theorem gap7_19_18_wc_195 : testOdd (walkStepPred 18 11 2 10773 19360) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_194 gap7_19_18_wo_173

theorem gap7_19_18_wc_196 : testOdd (walkStepPred 18 11 2 10773 19360) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_195 gap7_19_18_wo_185

theorem gap7_19_18_wc_197 : testOdd (walkStepPred 18 11 2 10773 19360) 12 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_196 gap7_19_18_wo_186

theorem gap7_19_18_wc_198 : testOdd (walkStepPred 18 11 2 10773 19360) 20 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_197 gap7_19_18_wo_190

theorem gap7_19_18_wc_199 : testOdd (walkStepPred 18 11 2 10773 19360) 30 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_198 gap7_19_18_wo_191

theorem gap7_19_18_w12_5 : walk 18 12 2 (case7_19.q+2) 10773 19360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_199

theorem gap7_19_18_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10773 || (gapBody case7_19 18) 10773 19360) = true := or_right_true (or_right_true gap7_19_18_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_203_pl : PLift (testOdd (walkStepPred 18 11 2 204687 368808) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_203 : testOdd (walkStepPred 18 11 2 204687 368808) 1 21 = true := gap7_19_18_wo_203_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_208_pl : PLift (testOdd (walkStepPred 18 10 1 4707801 8851392) 18 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_208 : testOdd (walkStepPred 18 10 1 4707801 8851392) 18 25 = true := gap7_19_18_wo_208_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_209_pl : PLift (testOdd (walkStepPred 18 10 1 4707801 8851392) 29 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_209 : testOdd (walkStepPred 18 10 1 4707801 8851392) 29 61 = true := gap7_19_18_wo_209_pl.down

theorem gap7_19_18_wc_210 : testOdd (walkStepPred 18 10 1 4707801 8851392) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_208 gap7_19_18_wo_209

theorem gap7_19_18_wk_207 : walk 18 11 1 (23+2) 4707801 8851392 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_210

theorem gap7_19_18_wh1_206 : (Nat.ble ((10^21-1)/23+1) 4707801 || walk 18 11 1 (23+2) 4707801 8851392) = true := or_right_true gap7_19_18_wk_207

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_211_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 4707801 8851392 368808 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_211 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 4707801 8851392 368808 = true := gap7_19_18_wh2_211_pl.down

theorem gap7_19_18_wp23_205 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 30 204687 368808 368808 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_206 gap7_19_18_wh2_211

theorem gap7_19_18_wo_204 : testOdd (walkStepPred 18 11 2 204687 368808) 1 23 = true := testOdd_one (or_right_true gap7_19_18_wp23_205)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_212_pl : PLift (testOdd (walkStepPred 18 11 2 204687 368808) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_212 : testOdd (walkStepPred 18 11 2 204687 368808) 2 25 = true := gap7_19_18_wo_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_217_pl : PLift (testOdd (walkStepPred 18 10 1 5935923 11064240) 24 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_217 : testOdd (walkStepPred 18 10 1 5935923 11064240) 24 31 = true := gap7_19_18_wo_217_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_218_pl : PLift (testOdd (walkStepPred 18 10 1 5935923 11064240) 13 79 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_218 : testOdd (walkStepPred 18 10 1 5935923 11064240) 13 79 = true := gap7_19_18_wo_218_pl.down

theorem gap7_19_18_wc_219 : testOdd (walkStepPred 18 10 1 5935923 11064240) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_217 gap7_19_18_wo_218

theorem gap7_19_18_wk_216 : walk 18 11 1 (29+2) 5935923 11064240 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_219

theorem gap7_19_18_wh1_215 : (Nat.ble ((10^21-1)/29+1) 5935923 || walk 18 11 1 (29+2) 5935923 11064240) = true := or_right_true gap7_19_18_wk_216

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_220_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 5935923 11064240 368808 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_220 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 5935923 11064240 368808 = true := gap7_19_18_wh2_220_pl.down

theorem gap7_19_18_wp29_214 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 30 204687 368808 368808 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_215 gap7_19_18_wh2_220

theorem gap7_19_18_wo_213 : testOdd (walkStepPred 18 11 2 204687 368808) 1 29 = true := testOdd_one (or_right_true gap7_19_18_wp29_214)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh1_223_pl : PLift ((Nat.ble ((10^21-1)/31+1) 6345297 || walk 18 11 1 (31+2) 6345297 11801856) = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh1_223 : (Nat.ble ((10^21-1)/31+1) 6345297 || walk 18 11 1 (31+2) 6345297 11801856) = true := gap7_19_18_wh1_223_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_224_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 6345297 11801856 368808 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_224 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 6345297 11801856 368808 = true := gap7_19_18_wh2_224_pl.down

theorem gap7_19_18_wp31_222 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 30 204687 368808 368808 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_223 gap7_19_18_wh2_224

theorem gap7_19_18_wo_221 : testOdd (walkStepPred 18 11 2 204687 368808) 1 31 = true := testOdd_one (or_right_true gap7_19_18_wp31_222)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_225_pl : PLift (testOdd (walkStepPred 18 11 2 204687 368808) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_225 : testOdd (walkStepPred 18 11 2 204687 368808) 8 33 = true := gap7_19_18_wo_225_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_226_pl : PLift (testOdd (walkStepPred 18 11 2 204687 368808) 20 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_226 : testOdd (walkStepPred 18 11 2 204687 368808) 20 49 = true := gap7_19_18_wo_226_pl.down

theorem gap7_19_18_wc_227 : testOdd (walkStepPred 18 11 2 204687 368808) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_203 gap7_19_18_wo_204

theorem gap7_19_18_wc_228 : testOdd (walkStepPred 18 11 2 204687 368808) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_227 gap7_19_18_wo_212

theorem gap7_19_18_wc_229 : testOdd (walkStepPred 18 11 2 204687 368808) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_228 gap7_19_18_wo_213

theorem gap7_19_18_wc_230 : testOdd (walkStepPred 18 11 2 204687 368808) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_229 gap7_19_18_wo_221

theorem gap7_19_18_wc_231 : testOdd (walkStepPred 18 11 2 204687 368808) 14 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_230 gap7_19_18_wo_225

theorem gap7_19_18_wc_232 : testOdd (walkStepPred 18 11 2 204687 368808) 34 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_231 gap7_19_18_wo_226

theorem gap7_19_18_w12_202 : walk 18 12 2 (case7_19.q+2) 204687 368808 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_232

theorem gap7_19_18_GL1h1_201 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 204687 || (gapBody case7_19 18) 204687 368808) = true := or_right_true (or_right_true gap7_19_18_w12_202)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_236_pl : PLift (testOdd (walkStepPred 18 11 2 3889053 7008320) 11 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_236 : testOdd (walkStepPred 18 11 2 3889053 7008320) 11 21 = true := gap7_19_18_wo_236_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_237_pl : PLift (testOdd (walkStepPred 18 11 2 3889053 7008320) 17 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_237 : testOdd (walkStepPred 18 11 2 3889053 7008320) 17 43 = true := gap7_19_18_wo_237_pl.down

theorem gap7_19_18_wc_238 : testOdd (walkStepPred 18 11 2 3889053 7008320) 28 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_236 gap7_19_18_wo_237

theorem gap7_19_18_w12_235 : walk 18 12 2 (case7_19.q+2) 3889053 7008320 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_238

theorem gap7_19_18_GL1h1_234 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3889053 || (gapBody case7_19 18) 3889053 7008320) = true := or_right_true (or_right_true gap7_19_18_w12_235)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_GL1h2_239_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 27 3889053 7008320 968 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_GL1h2_239 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 27 3889053 7008320 968 = true := gap7_19_18_GL1h2_239_pl.down

theorem gap7_19_18_GL1h2_233 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 28 204687 368808 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL1h1_234 gap7_19_18_GL1h2_239

theorem gap7_19_18_GL1h2_200 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 29 10773 19360 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL1h1_201 gap7_19_18_GL1h2_233

theorem gap7_19_18_GL1_3 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 30 567 968 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL1h1_4 gap7_19_18_GL1h2_200

theorem gap7_19_18_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 567 || (gapQ case7_19 18) 567 968) = true := or_right_true gap7_19_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_GL0h1_241_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 18) 3969 6897) = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_GL0h1_241 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 18) 3969 6897) = true := gap7_19_18_GL0h1_241_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_247_pl : PLift (testOdd (walkStepPred 18 11 2 527877 968000) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_247 : testOdd (walkStepPred 18 11 2 527877 968000) 1 21 = true := gap7_19_18_wo_247_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_252_pl : PLift (testOdd (walkStepPred 18 10 1 12141171 23232000) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_252 : testOdd (walkStepPred 18 10 1 12141171 23232000) 3 25 = true := gap7_19_18_wo_252_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_253_pl : PLift (testOdd (walkStepPred 18 10 1 12141171 23232000) 6 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_253 : testOdd (walkStepPred 18 10 1 12141171 23232000) 6 31 = true := gap7_19_18_wo_253_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_254_pl : PLift (testOdd (walkStepPred 18 10 1 12141171 23232000) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_254 : testOdd (walkStepPred 18 10 1 12141171 23232000) 2 43 = true := gap7_19_18_wo_254_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_255_pl : PLift (testOdd (walkStepPred 18 10 1 12141171 23232000) 6 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_255 : testOdd (walkStepPred 18 10 1 12141171 23232000) 6 47 = true := gap7_19_18_wo_255_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_256_pl : PLift (testOdd (walkStepPred 18 10 1 12141171 23232000) 43 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_256 : testOdd (walkStepPred 18 10 1 12141171 23232000) 43 59 = true := gap7_19_18_wo_256_pl.down

theorem gap7_19_18_wc_257 : testOdd (walkStepPred 18 10 1 12141171 23232000) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_252 gap7_19_18_wo_253

theorem gap7_19_18_wc_258 : testOdd (walkStepPred 18 10 1 12141171 23232000) 11 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_257 gap7_19_18_wo_254

theorem gap7_19_18_wc_259 : testOdd (walkStepPred 18 10 1 12141171 23232000) 17 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_258 gap7_19_18_wo_255

theorem gap7_19_18_wc_260 : testOdd (walkStepPred 18 10 1 12141171 23232000) 60 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_259 gap7_19_18_wo_256

theorem gap7_19_18_wk_251 : walk 18 11 1 (23+2) 12141171 23232000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_260

theorem gap7_19_18_wh1_250 : (Nat.ble ((10^21-1)/23+1) 12141171 || walk 18 11 1 (23+2) 12141171 23232000) = true := or_right_true gap7_19_18_wk_251

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_261_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 12141171 23232000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_261 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 12141171 23232000 968000 = true := gap7_19_18_wh2_261_pl.down

theorem gap7_19_18_wp23_249 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_250 gap7_19_18_wh2_261

theorem gap7_19_18_wo_248 : testOdd (walkStepPred 18 11 2 527877 968000) 1 23 = true := testOdd_one (or_right_true gap7_19_18_wp23_249)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_262_pl : PLift (testOdd (walkStepPred 18 11 2 527877 968000) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_262 : testOdd (walkStepPred 18 11 2 527877 968000) 2 25 = true := gap7_19_18_wo_262_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_271_pl : PLift (testOdd (walkStepPred 18 9 0 474561423 929280000) 13 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_271 : testOdd (walkStepPred 18 9 0 474561423 929280000) 13 47 = true := gap7_19_18_wo_271_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_272_pl : PLift (testOdd (walkStepPred 18 9 0 474561423 929280000) 84 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_272 : testOdd (walkStepPred 18 9 0 474561423 929280000) 84 73 = true := gap7_19_18_wo_272_pl.down

theorem gap7_19_18_wc_273 : testOdd (walkStepPred 18 9 0 474561423 929280000) 97 47 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_271 gap7_19_18_wo_272

theorem gap7_19_18_wk_270 : walk 18 10 0 (31+2) 474561423 929280000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_273

theorem gap7_19_18_wh1_269 : (Nat.ble ((10^21-1)/31+1) 474561423 || walk 18 10 0 (31+2) 474561423 929280000) = true := or_right_true gap7_19_18_wk_270

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_274_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 474561423 929280000 29040000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_274 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 474561423 929280000 29040000 = true := gap7_19_18_wh2_274_pl.down

theorem gap7_19_18_wp31_268 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 15308433 29040000 29040000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_269 gap7_19_18_wh2_274

theorem gap7_19_18_wo_267 : testOdd (walkStepPred 18 10 1 15308433 29040000) 1 31 = true := testOdd_one (or_right_true gap7_19_18_wp31_268)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_275_pl : PLift (testOdd (walkStepPred 18 10 1 15308433 29040000) 13 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_275 : testOdd (walkStepPred 18 10 1 15308433 29040000) 13 33 = true := gap7_19_18_wo_275_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_276_pl : PLift (testOdd (walkStepPred 18 10 1 15308433 29040000) 31 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_276 : testOdd (walkStepPred 18 10 1 15308433 29040000) 31 59 = true := gap7_19_18_wo_276_pl.down

theorem gap7_19_18_wc_277 : testOdd (walkStepPred 18 10 1 15308433 29040000) 14 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_267 gap7_19_18_wo_275

theorem gap7_19_18_wc_278 : testOdd (walkStepPred 18 10 1 15308433 29040000) 45 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_277 gap7_19_18_wo_276

theorem gap7_19_18_wk_266 : walk 18 11 1 (29+2) 15308433 29040000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_278

theorem gap7_19_18_wh1_265 : (Nat.ble ((10^21-1)/29+1) 15308433 || walk 18 11 1 (29+2) 15308433 29040000) = true := or_right_true gap7_19_18_wk_266

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_279_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 15308433 29040000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_279 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 15308433 29040000 968000 = true := gap7_19_18_wh2_279_pl.down

theorem gap7_19_18_wp29_264 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_265 gap7_19_18_wh2_279

theorem gap7_19_18_wo_263 : testOdd (walkStepPred 18 11 2 527877 968000) 1 29 = true := testOdd_one (or_right_true gap7_19_18_wp29_264)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh1_282_pl : PLift ((Nat.ble ((10^21-1)/31+1) 16364187 || walk 18 11 1 (31+2) 16364187 30976000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh1_282 : (Nat.ble ((10^21-1)/31+1) 16364187 || walk 18 11 1 (31+2) 16364187 30976000) = true := gap7_19_18_wh1_282_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wh2_283_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 16364187 30976000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wh2_283 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 16364187 30976000 968000 = true := gap7_19_18_wh2_283_pl.down

theorem gap7_19_18_wp31_281 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_wh1_282 gap7_19_18_wh2_283

theorem gap7_19_18_wo_280 : testOdd (walkStepPred 18 11 2 527877 968000) 1 31 = true := testOdd_one (or_right_true gap7_19_18_wp31_281)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_284_pl : PLift (testOdd (walkStepPred 18 11 2 527877 968000) 13 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_284 : testOdd (walkStepPred 18 11 2 527877 968000) 13 33 = true := gap7_19_18_wo_284_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_285_pl : PLift (testOdd (walkStepPred 18 11 2 527877 968000) 16 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_285 : testOdd (walkStepPred 18 11 2 527877 968000) 16 59 = true := gap7_19_18_wo_285_pl.down

theorem gap7_19_18_wc_286 : testOdd (walkStepPred 18 11 2 527877 968000) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_247 gap7_19_18_wo_248

theorem gap7_19_18_wc_287 : testOdd (walkStepPred 18 11 2 527877 968000) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_286 gap7_19_18_wo_262

theorem gap7_19_18_wc_288 : testOdd (walkStepPred 18 11 2 527877 968000) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_287 gap7_19_18_wo_263

theorem gap7_19_18_wc_289 : testOdd (walkStepPred 18 11 2 527877 968000) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_288 gap7_19_18_wo_280

theorem gap7_19_18_wc_290 : testOdd (walkStepPred 18 11 2 527877 968000) 19 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_289 gap7_19_18_wo_284

theorem gap7_19_18_wc_291 : testOdd (walkStepPred 18 11 2 527877 968000) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_290 gap7_19_18_wo_285

theorem gap7_19_18_w12_246 : walk 18 12 2 (case7_19.q+2) 527877 968000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_291

theorem gap7_19_18_GL1h1_245 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (gapBody case7_19 18) 527877 968000) = true := or_right_true (or_right_true gap7_19_18_w12_246)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_295_pl : PLift (testOdd (walkStepPred 18 11 2 10029663 18440400) 8 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_295 : testOdd (walkStepPred 18 11 2 10029663 18440400) 8 21 = true := gap7_19_18_wo_295_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_296_pl : PLift (testOdd (walkStepPred 18 11 2 10029663 18440400) 27 37 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_296 : testOdd (walkStepPred 18 11 2 10029663 18440400) 27 37 = true := gap7_19_18_wo_296_pl.down

theorem gap7_19_18_wc_297 : testOdd (walkStepPred 18 11 2 10029663 18440400) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_295 gap7_19_18_wo_296

theorem gap7_19_18_w12_294 : walk 18 12 2 (case7_19.q+2) 10029663 18440400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_297

theorem gap7_19_18_GL1h1_293 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10029663 || (gapBody case7_19 18) 10029663 18440400) = true := or_right_true (or_right_true gap7_19_18_w12_294)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_GL1h2_298_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 28 10029663 18440400 48400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_GL1h2_298 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 28 10029663 18440400 48400 = true := gap7_19_18_GL1h2_298_pl.down

theorem gap7_19_18_GL1h2_292 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 29 527877 968000 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL1h1_293 gap7_19_18_GL1h2_298

theorem gap7_19_18_GL1_244 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 30 27783 48400 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL1h1_245 gap7_19_18_GL1h2_292

theorem gap7_19_18_GL0h1_243 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 27783 || (gapQ case7_19 18) 27783 48400) = true := or_right_true gap7_19_18_GL1_244

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_304_pl : PLift (testOdd (walkStepPred 18 11 2 3695139 6778420) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_304 : testOdd (walkStepPred 18 11 2 3695139 6778420) 4 21 = true := gap7_19_18_wo_304_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_305_pl : PLift (testOdd (walkStepPred 18 11 2 3695139 6778420) 7 29 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_305 : testOdd (walkStepPred 18 11 2 3695139 6778420) 7 29 = true := gap7_19_18_wo_305_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_wo_306_pl : PLift (testOdd (walkStepPred 18 11 2 3695139 6778420) 24 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_wo_306 : testOdd (walkStepPred 18 11 2 3695139 6778420) 24 43 = true := gap7_19_18_wo_306_pl.down

theorem gap7_19_18_wc_307 : testOdd (walkStepPred 18 11 2 3695139 6778420) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wo_304 gap7_19_18_wo_305

theorem gap7_19_18_wc_308 : testOdd (walkStepPred 18 11 2 3695139 6778420) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_18_wc_307 gap7_19_18_wo_306

theorem gap7_19_18_w12_303 : walk 18 12 2 (case7_19.q+2) 3695139 6778420 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_18_wc_308

theorem gap7_19_18_GL1h1_302 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3695139 || (gapBody case7_19 18) 3695139 6778420) = true := or_right_true (or_right_true gap7_19_18_w12_303)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_GL1h2_309_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 29 3695139 6778420 338921 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_GL1h2_309 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 29 3695139 6778420 338921 = true := gap7_19_18_GL1h2_309_pl.down

theorem gap7_19_18_GL1_301 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 18) 30 194481 338921 338921 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL1h1_302 gap7_19_18_GL1h2_309

theorem gap7_19_18_GL0h1_300 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 194481 || (gapQ case7_19 18) 194481 338921) = true := or_right_true gap7_19_18_GL1_301

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_18_GL0h2_310_pl : PLift (powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 18) 26 194481 338921 121 = true) := ⟨by decide +kernel⟩
theorem gap7_19_18_GL0h2_310 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 18) 26 194481 338921 121 = true := gap7_19_18_GL0h2_310_pl.down

theorem gap7_19_18_GL0h2_299 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 18) 27 27783 48400 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL0h1_300 gap7_19_18_GL0h2_310

theorem gap7_19_18_GL0h2_242 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 18) 28 3969 6897 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL0h1_243 gap7_19_18_GL0h2_299

theorem gap7_19_18_GL0h2_240 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 18) 29 567 968 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL0h1_241 gap7_19_18_GL0h2_242

theorem gap7_19_18_gtop_1 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 18) 30 81 121 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_18_GL0h1_2 gap7_19_18_GL0h2_240

theorem gap7_19_18 : scanGap case7_19 18 = true := gap7_19_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_6_pl : PLift (testOdd (walkStepPred 42 11 2 10773 19360) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_6 : testOdd (walkStepPred 42 11 2 10773 19360) 1 21 = true := gap7_19_42_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_11_pl : PLift (testOdd (walkStepPred 42 10 1 247779 464640) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_11 : testOdd (walkStepPred 42 10 1 247779 464640) 3 25 = true := gap7_19_42_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_16_pl : PLift (testOdd (walkStepPred 42 9 0 7681149 14868480) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_16 : testOdd (walkStepPred 42 9 0 7681149 14868480) 5 33 = true := gap7_19_42_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_25_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 46815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_25 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 46815 = true := gap7_19_42_wo_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_26_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 49215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_26 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 49215 = true := gap7_19_42_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_27_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 51615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_27 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 51615 = true := gap7_19_42_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_28_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 54015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_28 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 54015 = true := gap7_19_42_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_29_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 56415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_29 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 56415 = true := gap7_19_42_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_30_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 58815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_30 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 58815 = true := gap7_19_42_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_31_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 61215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_31 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 61215 = true := gap7_19_42_wo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_32_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 63615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_32 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 63615 = true := gap7_19_42_wo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_33_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 66015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_33 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 66015 = true := gap7_19_42_wo_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_34_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 68415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_34 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 68415 = true := gap7_19_42_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_35_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 70815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_35 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 70815 = true := gap7_19_42_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_36_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 73215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_36 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 73215 = true := gap7_19_42_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_37_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 75615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_37 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 75615 = true := gap7_19_42_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_38_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 78015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_38 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 78015 = true := gap7_19_42_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_39_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 80415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_39 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 80415 = true := gap7_19_42_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_40_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 82815 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_40 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 82815 = true := gap7_19_42_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_41_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 85215 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_41 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 85215 = true := gap7_19_42_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_42_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 87615 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_42 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 87615 = true := gap7_19_42_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_43_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 90015 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_43 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 1200 90015 = true := gap7_19_42_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_44_pl : PLift (testOdd (walkStepPred 42 7 0 34019808921 68038164480) 609 92415 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_44 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 609 92415 = true := gap7_19_42_wo_44_pl.down

theorem gap7_19_42_wc_45 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 2400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_25 gap7_19_42_wo_26

theorem gap7_19_42_wc_46 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 3600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_45 gap7_19_42_wo_27

theorem gap7_19_42_wc_47 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 4800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_46 gap7_19_42_wo_28

theorem gap7_19_42_wc_48 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 6000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_47 gap7_19_42_wo_29

theorem gap7_19_42_wc_49 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 7200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_48 gap7_19_42_wo_30

theorem gap7_19_42_wc_50 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 8400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_49 gap7_19_42_wo_31

theorem gap7_19_42_wc_51 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 9600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_50 gap7_19_42_wo_32

theorem gap7_19_42_wc_52 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 10800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_51 gap7_19_42_wo_33

theorem gap7_19_42_wc_53 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 12000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_52 gap7_19_42_wo_34

theorem gap7_19_42_wc_54 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 13200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_53 gap7_19_42_wo_35

theorem gap7_19_42_wc_55 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 14400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_54 gap7_19_42_wo_36

theorem gap7_19_42_wc_56 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 15600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_55 gap7_19_42_wo_37

theorem gap7_19_42_wc_57 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 16800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_56 gap7_19_42_wo_38

theorem gap7_19_42_wc_58 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 18000 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_57 gap7_19_42_wo_39

theorem gap7_19_42_wc_59 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 19200 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_58 gap7_19_42_wo_40

theorem gap7_19_42_wc_60 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 20400 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_59 gap7_19_42_wo_41

theorem gap7_19_42_wc_61 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 21600 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_60 gap7_19_42_wo_42

theorem gap7_19_42_wc_62 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 22800 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_61 gap7_19_42_wo_43

theorem gap7_19_42_wc_63 : testOdd (walkStepPred 42 7 0 34019808921 68038164480) 23409 46815 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_62 gap7_19_42_wo_44

theorem gap7_19_42_wk_24 : walk 42 8 0 (103+2) 34019808921 68038164480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_63

theorem gap7_19_42_wh1_23 : (Nat.ble ((10^21-1)/103+1) 34019808921 || walk 42 8 0 (103+2) 34019808921 68038164480) = true := or_right_true gap7_19_42_wk_24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_64_pl : PLift (powLoop 103 ((10^21-1)/103+1) (walk 42 8 0 (103+2)) 29 34019808921 68038164480 654213120 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_64 : powLoop 103 ((10^21-1)/103+1) (walk 42 8 0 (103+2)) 29 34019808921 68038164480 654213120 = true := gap7_19_42_wh2_64_pl.down

theorem gap7_19_42_wp103_22 : powLoop 103 ((10^21-1)/103+1) (walk 42 8 0 (103+2)) 30 330289407 654213120 654213120 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_23 gap7_19_42_wh2_64

theorem gap7_19_42_wo_21 : testOdd (walkStepPred 42 8 0 330289407 654213120) 1 103 = true := testOdd_one (or_right_true gap7_19_42_wp103_22)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_65_pl : PLift (testOdd (walkStepPred 42 8 0 330289407 654213120) 156 105 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_65 : testOdd (walkStepPred 42 8 0 330289407 654213120) 156 105 = true := gap7_19_42_wo_65_pl.down

theorem gap7_19_42_wc_66 : testOdd (walkStepPred 42 8 0 330289407 654213120) 157 103 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_21 gap7_19_42_wo_65

theorem gap7_19_42_wk_20 : walk 42 9 0 (43+2) 330289407 654213120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_66

theorem gap7_19_42_wh1_19 : (Nat.ble ((10^21-1)/43+1) 330289407 || walk 42 9 0 (43+2) 330289407 654213120) = true := or_right_true gap7_19_42_wk_20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_67_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 42 9 0 (43+2)) 29 330289407 654213120 14868480 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_67 : powLoop 43 ((10^21-1)/43+1) (walk 42 9 0 (43+2)) 29 330289407 654213120 14868480 = true := gap7_19_42_wh2_67_pl.down

theorem gap7_19_42_wp43_18 : powLoop 43 ((10^21-1)/43+1) (walk 42 9 0 (43+2)) 30 7681149 14868480 14868480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_19 gap7_19_42_wh2_67

theorem gap7_19_42_wo_17 : testOdd (walkStepPred 42 9 0 7681149 14868480) 1 43 = true := testOdd_one (or_right_true gap7_19_42_wp43_18)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_68_pl : PLift (testOdd (walkStepPred 42 9 0 7681149 14868480) 14 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_68 : testOdd (walkStepPred 42 9 0 7681149 14868480) 14 45 = true := gap7_19_42_wo_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_69_pl : PLift (testOdd (walkStepPred 42 9 0 7681149 14868480) 60 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_69 : testOdd (walkStepPred 42 9 0 7681149 14868480) 60 73 = true := gap7_19_42_wo_69_pl.down

theorem gap7_19_42_wc_70 : testOdd (walkStepPred 42 9 0 7681149 14868480) 6 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_16 gap7_19_42_wo_17

theorem gap7_19_42_wc_71 : testOdd (walkStepPred 42 9 0 7681149 14868480) 20 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_70 gap7_19_42_wo_68

theorem gap7_19_42_wc_72 : testOdd (walkStepPred 42 9 0 7681149 14868480) 80 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_71 gap7_19_42_wo_69

theorem gap7_19_42_wk_15 : walk 42 10 0 (31+2) 7681149 14868480 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_72

theorem gap7_19_42_wh1_14 : (Nat.ble ((10^21-1)/31+1) 7681149 || walk 42 10 0 (31+2) 7681149 14868480) = true := or_right_true gap7_19_42_wk_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_73_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 42 10 0 (31+2)) 29 7681149 14868480 464640 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_73 : powLoop 31 ((10^21-1)/31+1) (walk 42 10 0 (31+2)) 29 7681149 14868480 464640 = true := gap7_19_42_wh2_73_pl.down

theorem gap7_19_42_wp31_13 : powLoop 31 ((10^21-1)/31+1) (walk 42 10 0 (31+2)) 30 247779 464640 464640 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_14 gap7_19_42_wh2_73

theorem gap7_19_42_wo_12 : testOdd (walkStepPred 42 10 1 247779 464640) 1 31 = true := testOdd_one (or_right_true gap7_19_42_wp31_13)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_74_pl : PLift (testOdd (walkStepPred 42 10 1 247779 464640) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_74 : testOdd (walkStepPred 42 10 1 247779 464640) 5 33 = true := gap7_19_42_wo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_75_pl : PLift (testOdd (walkStepPred 42 10 1 247779 464640) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_75 : testOdd (walkStepPred 42 10 1 247779 464640) 2 43 = true := gap7_19_42_wo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_76_pl : PLift (testOdd (walkStepPred 42 10 1 247779 464640) 10 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_76 : testOdd (walkStepPred 42 10 1 247779 464640) 10 47 = true := gap7_19_42_wo_76_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_77_pl : PLift (testOdd (walkStepPred 42 10 1 247779 464640) 26 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_77 : testOdd (walkStepPred 42 10 1 247779 464640) 26 67 = true := gap7_19_42_wo_77_pl.down

theorem gap7_19_42_wc_78 : testOdd (walkStepPred 42 10 1 247779 464640) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_11 gap7_19_42_wo_12

theorem gap7_19_42_wc_79 : testOdd (walkStepPred 42 10 1 247779 464640) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_78 gap7_19_42_wo_74

theorem gap7_19_42_wc_80 : testOdd (walkStepPred 42 10 1 247779 464640) 11 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_79 gap7_19_42_wo_75

theorem gap7_19_42_wc_81 : testOdd (walkStepPred 42 10 1 247779 464640) 21 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_80 gap7_19_42_wo_76

theorem gap7_19_42_wc_82 : testOdd (walkStepPred 42 10 1 247779 464640) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_81 gap7_19_42_wo_77

theorem gap7_19_42_wk_10 : walk 42 11 1 (23+2) 247779 464640 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_82

theorem gap7_19_42_wh1_9 : (Nat.ble ((10^21-1)/23+1) 247779 || walk 42 11 1 (23+2) 247779 464640) = true := or_right_true gap7_19_42_wk_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_86_pl : PLift (testOdd (walkStepPred 42 10 1 5698917 10706080) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_86 : testOdd (walkStepPred 42 10 1 5698917 10706080) 3 25 = true := gap7_19_42_wo_86_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_87_pl : PLift (testOdd (walkStepPred 42 10 1 5698917 10706080) 5 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_87 : testOdd (walkStepPred 42 10 1 5698917 10706080) 5 31 = true := gap7_19_42_wo_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_88_pl : PLift (testOdd (walkStepPred 42 10 1 5698917 10706080) 4 41 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_88 : testOdd (walkStepPred 42 10 1 5698917 10706080) 4 41 = true := gap7_19_42_wo_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_89_pl : PLift (testOdd (walkStepPred 42 10 1 5698917 10706080) 35 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_89 : testOdd (walkStepPred 42 10 1 5698917 10706080) 35 49 = true := gap7_19_42_wo_89_pl.down

theorem gap7_19_42_wc_90 : testOdd (walkStepPred 42 10 1 5698917 10706080) 8 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_86 gap7_19_42_wo_87

theorem gap7_19_42_wc_91 : testOdd (walkStepPred 42 10 1 5698917 10706080) 12 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_90 gap7_19_42_wo_88

theorem gap7_19_42_wc_92 : testOdd (walkStepPred 42 10 1 5698917 10706080) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_91 gap7_19_42_wo_89

theorem gap7_19_42_wk_85 : walk 42 11 1 (23+2) 5698917 10706080 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_92

theorem gap7_19_42_wh1_84 : (Nat.ble ((10^21-1)/23+1) 5698917 || walk 42 11 1 (23+2) 5698917 10706080) = true := or_right_true gap7_19_42_wk_85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_93_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 28 5698917 10706080 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_93 : powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 28 5698917 10706080 19360 = true := gap7_19_42_wh2_93_pl.down

theorem gap7_19_42_wh2_83 : powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 29 247779 464640 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_84 gap7_19_42_wh2_93

theorem gap7_19_42_wp23_8 : powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_9 gap7_19_42_wh2_83

theorem gap7_19_42_wo_7 : testOdd (walkStepPred 42 11 2 10773 19360) 1 23 = true := testOdd_one (or_right_true gap7_19_42_wp23_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_94_pl : PLift (testOdd (walkStepPred 42 11 2 10773 19360) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_94 : testOdd (walkStepPred 42 11 2 10773 19360) 2 25 = true := gap7_19_42_wo_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_103_pl : PLift (testOdd (walkStepPred 42 9 0 9684927 18585600) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_103 : testOdd (walkStepPred 42 9 0 9684927 18585600) 8 33 = true := gap7_19_42_wo_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_104_pl : PLift (testOdd (walkStepPred 42 9 0 9684927 18585600) 30 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_104 : testOdd (walkStepPred 42 9 0 9684927 18585600) 30 49 = true := gap7_19_42_wo_104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_105_pl : PLift (testOdd (walkStepPred 42 9 0 9684927 18585600) 21 109 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_105 : testOdd (walkStepPred 42 9 0 9684927 18585600) 21 109 = true := gap7_19_42_wo_105_pl.down

theorem gap7_19_42_wc_106 : testOdd (walkStepPred 42 9 0 9684927 18585600) 38 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_103 gap7_19_42_wo_104

theorem gap7_19_42_wc_107 : testOdd (walkStepPred 42 9 0 9684927 18585600) 59 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_106 gap7_19_42_wo_105

theorem gap7_19_42_wk_102 : walk 42 10 0 (31+2) 9684927 18585600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_107

theorem gap7_19_42_wh1_101 : (Nat.ble ((10^21-1)/31+1) 9684927 || walk 42 10 0 (31+2) 9684927 18585600) = true := or_right_true gap7_19_42_wk_102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_108_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 42 10 0 (31+2)) 29 9684927 18585600 580800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_108 : powLoop 31 ((10^21-1)/31+1) (walk 42 10 0 (31+2)) 29 9684927 18585600 580800 = true := gap7_19_42_wh2_108_pl.down

theorem gap7_19_42_wp31_100 : powLoop 31 ((10^21-1)/31+1) (walk 42 10 0 (31+2)) 30 312417 580800 580800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_101 gap7_19_42_wh2_108

theorem gap7_19_42_wo_99 : testOdd (walkStepPred 42 10 1 312417 580800) 1 31 = true := testOdd_one (or_right_true gap7_19_42_wp31_100)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_109_pl : PLift (testOdd (walkStepPred 42 10 1 312417 580800) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_109 : testOdd (walkStepPred 42 10 1 312417 580800) 8 33 = true := gap7_19_42_wo_109_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_110_pl : PLift (testOdd (walkStepPred 42 10 1 312417 580800) 28 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_110 : testOdd (walkStepPred 42 10 1 312417 580800) 28 49 = true := gap7_19_42_wo_110_pl.down

theorem gap7_19_42_wc_111 : testOdd (walkStepPred 42 10 1 312417 580800) 9 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_99 gap7_19_42_wo_109

theorem gap7_19_42_wc_112 : testOdd (walkStepPred 42 10 1 312417 580800) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_111 gap7_19_42_wo_110

theorem gap7_19_42_wk_98 : walk 42 11 1 (29+2) 312417 580800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_112

theorem gap7_19_42_wh1_97 : (Nat.ble ((10^21-1)/29+1) 312417 || walk 42 11 1 (29+2) 312417 580800) = true := or_right_true gap7_19_42_wk_98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_116_pl : PLift (testOdd (walkStepPred 42 10 1 9060093 16862560) 8 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_116 : testOdd (walkStepPred 42 10 1 9060093 16862560) 8 31 = true := gap7_19_42_wo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_117_pl : PLift (testOdd (walkStepPred 42 10 1 9060093 16862560) 29 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_117 : testOdd (walkStepPred 42 10 1 9060093 16862560) 29 47 = true := gap7_19_42_wo_117_pl.down

theorem gap7_19_42_wc_118 : testOdd (walkStepPred 42 10 1 9060093 16862560) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_116 gap7_19_42_wo_117

theorem gap7_19_42_wk_115 : walk 42 11 1 (29+2) 9060093 16862560 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_118

theorem gap7_19_42_wh1_114 : (Nat.ble ((10^21-1)/29+1) 9060093 || walk 42 11 1 (29+2) 9060093 16862560) = true := or_right_true gap7_19_42_wk_115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_119_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 28 9060093 16862560 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_119 : powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 28 9060093 16862560 19360 = true := gap7_19_42_wh2_119_pl.down

theorem gap7_19_42_wh2_113 : powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 29 312417 580800 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_114 gap7_19_42_wh2_119

theorem gap7_19_42_wp29_96 : powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_97 gap7_19_42_wh2_113

theorem gap7_19_42_wo_95 : testOdd (walkStepPred 42 11 2 10773 19360) 1 29 = true := testOdd_one (or_right_true gap7_19_42_wp29_96)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_124_pl : PLift (testOdd (walkStepPred 42 10 1 333963 619520) 4 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_124 : testOdd (walkStepPred 42 10 1 333963 619520) 4 33 = true := gap7_19_42_wo_124_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_129_pl : PLift (testOdd (walkStepPred 42 9 0 13692483 26019840) 27 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_129 : testOdd (walkStepPred 42 9 0 13692483 26019840) 27 43 = true := gap7_19_42_wo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_130_pl : PLift (testOdd (walkStepPred 42 9 0 13692483 26019840) 15 97 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_130 : testOdd (walkStepPred 42 9 0 13692483 26019840) 15 97 = true := gap7_19_42_wo_130_pl.down

theorem gap7_19_42_wc_131 : testOdd (walkStepPred 42 9 0 13692483 26019840) 42 43 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_129 gap7_19_42_wo_130

theorem gap7_19_42_wk_128 : walk 42 10 0 (41+2) 13692483 26019840 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_131

theorem gap7_19_42_wh1_127 : (Nat.ble ((10^21-1)/41+1) 13692483 || walk 42 10 0 (41+2) 13692483 26019840) = true := or_right_true gap7_19_42_wk_128

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_132_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 42 10 0 (41+2)) 29 13692483 26019840 619520 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_132 : powLoop 41 ((10^21-1)/41+1) (walk 42 10 0 (41+2)) 29 13692483 26019840 619520 = true := gap7_19_42_wh2_132_pl.down

theorem gap7_19_42_wp41_126 : powLoop 41 ((10^21-1)/41+1) (walk 42 10 0 (41+2)) 30 333963 619520 619520 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_127 gap7_19_42_wh2_132

theorem gap7_19_42_wo_125 : testOdd (walkStepPred 42 10 1 333963 619520) 1 41 = true := testOdd_one (or_right_true gap7_19_42_wp41_126)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_133_pl : PLift (testOdd (walkStepPred 42 10 1 333963 619520) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_133 : testOdd (walkStepPred 42 10 1 333963 619520) 2 43 = true := gap7_19_42_wo_133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_134_pl : PLift (testOdd (walkStepPred 42 10 1 333963 619520) 10 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_134 : testOdd (walkStepPred 42 10 1 333963 619520) 10 47 = true := gap7_19_42_wo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_135_pl : PLift (testOdd (walkStepPred 42 10 1 333963 619520) 16 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_135 : testOdd (walkStepPred 42 10 1 333963 619520) 16 67 = true := gap7_19_42_wo_135_pl.down

theorem gap7_19_42_wc_136 : testOdd (walkStepPred 42 10 1 333963 619520) 5 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_124 gap7_19_42_wo_125

theorem gap7_19_42_wc_137 : testOdd (walkStepPred 42 10 1 333963 619520) 7 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_136 gap7_19_42_wo_133

theorem gap7_19_42_wc_138 : testOdd (walkStepPred 42 10 1 333963 619520) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_137 gap7_19_42_wo_134

theorem gap7_19_42_wc_139 : testOdd (walkStepPred 42 10 1 333963 619520) 33 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_138 gap7_19_42_wo_135

theorem gap7_19_42_wk_123 : walk 42 11 1 (31+2) 333963 619520 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_139

theorem gap7_19_42_wh1_122 : (Nat.ble ((10^21-1)/31+1) 333963 || walk 42 11 1 (31+2) 333963 619520) = true := or_right_true gap7_19_42_wk_123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_140_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 42 11 1 (31+2)) 29 333963 619520 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_140 : powLoop 31 ((10^21-1)/31+1) (walk 42 11 1 (31+2)) 29 333963 619520 19360 = true := gap7_19_42_wh2_140_pl.down

theorem gap7_19_42_wp31_121 : powLoop 31 ((10^21-1)/31+1) (walk 42 11 1 (31+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_122 gap7_19_42_wh2_140

theorem gap7_19_42_wo_120 : testOdd (walkStepPred 42 11 2 10773 19360) 1 31 = true := testOdd_one (or_right_true gap7_19_42_wp31_121)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_141_pl : PLift (testOdd (walkStepPred 42 11 2 10773 19360) 4 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_141 : testOdd (walkStepPred 42 11 2 10773 19360) 4 33 = true := gap7_19_42_wo_141_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_146_pl : PLift (testOdd (walkStepPred 42 10 1 441693 813120) 14 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_146 : testOdd (walkStepPred 42 10 1 441693 813120) 14 43 = true := gap7_19_42_wo_146_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_147_pl : PLift (testOdd (walkStepPred 42 10 1 441693 813120) 10 71 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_147 : testOdd (walkStepPred 42 10 1 441693 813120) 10 71 = true := gap7_19_42_wo_147_pl.down

theorem gap7_19_42_wc_148 : testOdd (walkStepPred 42 10 1 441693 813120) 24 43 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_146 gap7_19_42_wo_147

theorem gap7_19_42_wk_145 : walk 42 11 1 (41+2) 441693 813120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_148

theorem gap7_19_42_wh1_144 : (Nat.ble ((10^21-1)/41+1) 441693 || walk 42 11 1 (41+2) 441693 813120) = true := or_right_true gap7_19_42_wk_145

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_149_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 42 11 1 (41+2)) 29 441693 813120 19360 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_149 : powLoop 41 ((10^21-1)/41+1) (walk 42 11 1 (41+2)) 29 441693 813120 19360 = true := gap7_19_42_wh2_149_pl.down

theorem gap7_19_42_wp41_143 : powLoop 41 ((10^21-1)/41+1) (walk 42 11 1 (41+2)) 30 10773 19360 19360 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_144 gap7_19_42_wh2_149

theorem gap7_19_42_wo_142 : testOdd (walkStepPred 42 11 2 10773 19360) 1 41 = true := testOdd_one (or_right_true gap7_19_42_wp41_143)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_150_pl : PLift (testOdd (walkStepPred 42 11 2 10773 19360) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_150 : testOdd (walkStepPred 42 11 2 10773 19360) 2 43 = true := gap7_19_42_wo_150_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_151_pl : PLift (testOdd (walkStepPred 42 11 2 10773 19360) 7 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_151 : testOdd (walkStepPred 42 11 2 10773 19360) 7 47 = true := gap7_19_42_wo_151_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_152_pl : PLift (testOdd (walkStepPred 42 11 2 10773 19360) 10 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_152 : testOdd (walkStepPred 42 11 2 10773 19360) 10 61 = true := gap7_19_42_wo_152_pl.down

theorem gap7_19_42_wc_153 : testOdd (walkStepPred 42 11 2 10773 19360) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_6 gap7_19_42_wo_7

theorem gap7_19_42_wc_154 : testOdd (walkStepPred 42 11 2 10773 19360) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_153 gap7_19_42_wo_94

theorem gap7_19_42_wc_155 : testOdd (walkStepPred 42 11 2 10773 19360) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_154 gap7_19_42_wo_95

theorem gap7_19_42_wc_156 : testOdd (walkStepPred 42 11 2 10773 19360) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_155 gap7_19_42_wo_120

theorem gap7_19_42_wc_157 : testOdd (walkStepPred 42 11 2 10773 19360) 10 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_156 gap7_19_42_wo_141

theorem gap7_19_42_wc_158 : testOdd (walkStepPred 42 11 2 10773 19360) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_157 gap7_19_42_wo_142

theorem gap7_19_42_wc_159 : testOdd (walkStepPred 42 11 2 10773 19360) 13 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_158 gap7_19_42_wo_150

theorem gap7_19_42_wc_160 : testOdd (walkStepPred 42 11 2 10773 19360) 20 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_159 gap7_19_42_wo_151

theorem gap7_19_42_wc_161 : testOdd (walkStepPred 42 11 2 10773 19360) 30 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_160 gap7_19_42_wo_152

theorem gap7_19_42_w12_5 : walk 42 12 2 (case7_19.q+2) 10773 19360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_161

theorem gap7_19_42_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 10773 || (gapBody case7_19 42) 10773 19360) = true := or_right_true (or_right_true gap7_19_42_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_165_pl : PLift (testOdd (walkStepPred 42 11 2 204687 368808) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_165 : testOdd (walkStepPred 42 11 2 204687 368808) 5 21 = true := gap7_19_42_wo_165_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_166_pl : PLift (testOdd (walkStepPred 42 11 2 204687 368808) 9 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_166 : testOdd (walkStepPred 42 11 2 204687 368808) 9 31 = true := gap7_19_42_wo_166_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_167_pl : PLift (testOdd (walkStepPred 42 11 2 204687 368808) 20 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_167 : testOdd (walkStepPred 42 11 2 204687 368808) 20 49 = true := gap7_19_42_wo_167_pl.down

theorem gap7_19_42_wc_168 : testOdd (walkStepPred 42 11 2 204687 368808) 14 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_165 gap7_19_42_wo_166

theorem gap7_19_42_wc_169 : testOdd (walkStepPred 42 11 2 204687 368808) 34 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_168 gap7_19_42_wo_167

theorem gap7_19_42_w12_164 : walk 42 12 2 (case7_19.q+2) 204687 368808 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_169

theorem gap7_19_42_GL1h1_163 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 204687 || (gapBody case7_19 42) 204687 368808) = true := or_right_true (or_right_true gap7_19_42_w12_164)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_173_pl : PLift (testOdd (walkStepPred 42 11 2 3889053 7008320) 11 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_173 : testOdd (walkStepPred 42 11 2 3889053 7008320) 11 21 = true := gap7_19_42_wo_173_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_174_pl : PLift (testOdd (walkStepPred 42 11 2 3889053 7008320) 17 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_174 : testOdd (walkStepPred 42 11 2 3889053 7008320) 17 43 = true := gap7_19_42_wo_174_pl.down

theorem gap7_19_42_wc_175 : testOdd (walkStepPred 42 11 2 3889053 7008320) 28 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_173 gap7_19_42_wo_174

theorem gap7_19_42_w12_172 : walk 42 12 2 (case7_19.q+2) 3889053 7008320 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_175

theorem gap7_19_42_GL1h1_171 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3889053 || (gapBody case7_19 42) 3889053 7008320) = true := or_right_true (or_right_true gap7_19_42_w12_172)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_GL1h2_176_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 27 3889053 7008320 968 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_GL1h2_176 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 27 3889053 7008320 968 = true := gap7_19_42_GL1h2_176_pl.down

theorem gap7_19_42_GL1h2_170 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 28 204687 368808 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL1h1_171 gap7_19_42_GL1h2_176

theorem gap7_19_42_GL1h2_162 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 29 10773 19360 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL1h1_163 gap7_19_42_GL1h2_170

theorem gap7_19_42_GL1_3 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 30 567 968 968 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL1h1_4 gap7_19_42_GL1h2_162

theorem gap7_19_42_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 567 || (gapQ case7_19 42) 567 968) = true := or_right_true gap7_19_42_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_GL0h1_178_pl : PLift ((Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 42) 3969 6897) = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_GL0h1_178 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3969 || (gapQ case7_19 42) 3969 6897) = true := gap7_19_42_GL0h1_178_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_184_pl : PLift (testOdd (walkStepPred 42 11 2 527877 968000) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_184 : testOdd (walkStepPred 42 11 2 527877 968000) 1 21 = true := gap7_19_42_wo_184_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_189_pl : PLift (testOdd (walkStepPred 42 10 1 12141171 23232000) 17 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_189 : testOdd (walkStepPred 42 10 1 12141171 23232000) 17 25 = true := gap7_19_42_wo_189_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_190_pl : PLift (testOdd (walkStepPred 42 10 1 12141171 23232000) 43 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_190 : testOdd (walkStepPred 42 10 1 12141171 23232000) 43 59 = true := gap7_19_42_wo_190_pl.down

theorem gap7_19_42_wc_191 : testOdd (walkStepPred 42 10 1 12141171 23232000) 60 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_189 gap7_19_42_wo_190

theorem gap7_19_42_wk_188 : walk 42 11 1 (23+2) 12141171 23232000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_191

theorem gap7_19_42_wh1_187 : (Nat.ble ((10^21-1)/23+1) 12141171 || walk 42 11 1 (23+2) 12141171 23232000) = true := or_right_true gap7_19_42_wk_188

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_192_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 29 12141171 23232000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_192 : powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 29 12141171 23232000 968000 = true := gap7_19_42_wh2_192_pl.down

theorem gap7_19_42_wp23_186 : powLoop 23 ((10^21-1)/23+1) (walk 42 11 1 (23+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_187 gap7_19_42_wh2_192

theorem gap7_19_42_wo_185 : testOdd (walkStepPred 42 11 2 527877 968000) 1 23 = true := testOdd_one (or_right_true gap7_19_42_wp23_186)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_193_pl : PLift (testOdd (walkStepPred 42 11 2 527877 968000) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_193 : testOdd (walkStepPred 42 11 2 527877 968000) 2 25 = true := gap7_19_42_wo_193_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_198_pl : PLift (testOdd (walkStepPred 42 10 1 15308433 29040000) 11 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_198 : testOdd (walkStepPred 42 10 1 15308433 29040000) 11 31 = true := gap7_19_42_wo_198_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_199_pl : PLift (testOdd (walkStepPred 42 10 1 15308433 29040000) 34 53 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_199 : testOdd (walkStepPred 42 10 1 15308433 29040000) 34 53 = true := gap7_19_42_wo_199_pl.down

theorem gap7_19_42_wc_200 : testOdd (walkStepPred 42 10 1 15308433 29040000) 45 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_198 gap7_19_42_wo_199

theorem gap7_19_42_wk_197 : walk 42 11 1 (29+2) 15308433 29040000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_200

theorem gap7_19_42_wh1_196 : (Nat.ble ((10^21-1)/29+1) 15308433 || walk 42 11 1 (29+2) 15308433 29040000) = true := or_right_true gap7_19_42_wk_197

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_201_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 29 15308433 29040000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_201 : powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 29 15308433 29040000 968000 = true := gap7_19_42_wh2_201_pl.down

theorem gap7_19_42_wp29_195 : powLoop 29 ((10^21-1)/29+1) (walk 42 11 1 (29+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_196 gap7_19_42_wh2_201

theorem gap7_19_42_wo_194 : testOdd (walkStepPred 42 11 2 527877 968000) 1 29 = true := testOdd_one (or_right_true gap7_19_42_wp29_195)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_206_pl : PLift (testOdd (walkStepPred 42 10 1 16364187 30976000) 20 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_206 : testOdd (walkStepPred 42 10 1 16364187 30976000) 20 33 = true := gap7_19_42_wo_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_207_pl : PLift (testOdd (walkStepPred 42 10 1 16364187 30976000) 21 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_207 : testOdd (walkStepPred 42 10 1 16364187 30976000) 21 73 = true := gap7_19_42_wo_207_pl.down

theorem gap7_19_42_wc_208 : testOdd (walkStepPred 42 10 1 16364187 30976000) 41 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_206 gap7_19_42_wo_207

theorem gap7_19_42_wk_205 : walk 42 11 1 (31+2) 16364187 30976000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_208

theorem gap7_19_42_wh1_204 : (Nat.ble ((10^21-1)/31+1) 16364187 || walk 42 11 1 (31+2) 16364187 30976000) = true := or_right_true gap7_19_42_wk_205

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wh2_209_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 42 11 1 (31+2)) 29 16364187 30976000 968000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wh2_209 : powLoop 31 ((10^21-1)/31+1) (walk 42 11 1 (31+2)) 29 16364187 30976000 968000 = true := gap7_19_42_wh2_209_pl.down

theorem gap7_19_42_wp31_203 : powLoop 31 ((10^21-1)/31+1) (walk 42 11 1 (31+2)) 30 527877 968000 968000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_wh1_204 gap7_19_42_wh2_209

theorem gap7_19_42_wo_202 : testOdd (walkStepPred 42 11 2 527877 968000) 1 31 = true := testOdd_one (or_right_true gap7_19_42_wp31_203)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_210_pl : PLift (testOdd (walkStepPred 42 11 2 527877 968000) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_210 : testOdd (walkStepPred 42 11 2 527877 968000) 5 33 = true := gap7_19_42_wo_210_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_211_pl : PLift (testOdd (walkStepPred 42 11 2 527877 968000) 24 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_211 : testOdd (walkStepPred 42 11 2 527877 968000) 24 43 = true := gap7_19_42_wo_211_pl.down

theorem gap7_19_42_wc_212 : testOdd (walkStepPred 42 11 2 527877 968000) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_184 gap7_19_42_wo_185

theorem gap7_19_42_wc_213 : testOdd (walkStepPred 42 11 2 527877 968000) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_212 gap7_19_42_wo_193

theorem gap7_19_42_wc_214 : testOdd (walkStepPred 42 11 2 527877 968000) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_213 gap7_19_42_wo_194

theorem gap7_19_42_wc_215 : testOdd (walkStepPred 42 11 2 527877 968000) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_214 gap7_19_42_wo_202

theorem gap7_19_42_wc_216 : testOdd (walkStepPred 42 11 2 527877 968000) 11 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_215 gap7_19_42_wo_210

theorem gap7_19_42_wc_217 : testOdd (walkStepPred 42 11 2 527877 968000) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_216 gap7_19_42_wo_211

theorem gap7_19_42_w12_183 : walk 42 12 2 (case7_19.q+2) 527877 968000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_217

theorem gap7_19_42_GL1h1_182 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 527877 || (gapBody case7_19 42) 527877 968000) = true := or_right_true (or_right_true gap7_19_42_w12_183)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_GL1h2_218_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 29 527877 968000 48400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_GL1h2_218 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 29 527877 968000 48400 = true := gap7_19_42_GL1h2_218_pl.down

theorem gap7_19_42_GL1_181 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 30 27783 48400 48400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL1h1_182 gap7_19_42_GL1h2_218

theorem gap7_19_42_GL0h1_180 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 27783 || (gapQ case7_19 42) 27783 48400) = true := or_right_true gap7_19_42_GL1_181

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_224_pl : PLift (testOdd (walkStepPred 42 11 2 3695139 6778420) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_224 : testOdd (walkStepPred 42 11 2 3695139 6778420) 4 21 = true := gap7_19_42_wo_224_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_225_pl : PLift (testOdd (walkStepPred 42 11 2 3695139 6778420) 6 29 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_225 : testOdd (walkStepPred 42 11 2 3695139 6778420) 6 29 = true := gap7_19_42_wo_225_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_wo_226_pl : PLift (testOdd (walkStepPred 42 11 2 3695139 6778420) 25 41 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_wo_226 : testOdd (walkStepPred 42 11 2 3695139 6778420) 25 41 = true := gap7_19_42_wo_226_pl.down

theorem gap7_19_42_wc_227 : testOdd (walkStepPred 42 11 2 3695139 6778420) 10 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wo_224 gap7_19_42_wo_225

theorem gap7_19_42_wc_228 : testOdd (walkStepPred 42 11 2 3695139 6778420) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap7_19_42_wc_227 gap7_19_42_wo_226

theorem gap7_19_42_w12_223 : walk 42 12 2 (case7_19.q+2) 3695139 6778420 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_42_wc_228

theorem gap7_19_42_GL1h1_222 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 3695139 || (gapBody case7_19 42) 3695139 6778420) = true := or_right_true (or_right_true gap7_19_42_w12_223)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_GL1h2_229_pl : PLift (powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 29 3695139 6778420 338921 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_GL1h2_229 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 29 3695139 6778420 338921 = true := gap7_19_42_GL1h2_229_pl.down

theorem gap7_19_42_GL1_221 : powLoop case7_19.q ((10^21-1)/(case7_19.q^2)+1) (gapBody case7_19 42) 30 194481 338921 338921 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL1h1_222 gap7_19_42_GL1h2_229

theorem gap7_19_42_GL0h1_220 : (Nat.ble ((10^21-1)/(case7_19.q^2)+1) 194481 || (gapQ case7_19 42) 194481 338921) = true := or_right_true gap7_19_42_GL1_221

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_42_GL0h2_230_pl : PLift (powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 42) 26 194481 338921 121 = true) := ⟨by decide +kernel⟩
theorem gap7_19_42_GL0h2_230 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 42) 26 194481 338921 121 = true := gap7_19_42_GL0h2_230_pl.down

theorem gap7_19_42_GL0h2_219 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 42) 27 27783 48400 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL0h1_220 gap7_19_42_GL0h2_230

theorem gap7_19_42_GL0h2_179 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 42) 28 3969 6897 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL0h1_180 gap7_19_42_GL0h2_219

theorem gap7_19_42_GL0h2_177 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 42) 29 567 968 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL0h1_178 gap7_19_42_GL0h2_179

theorem gap7_19_42_gtop_1 : powLoop case7_19.p ((10^21-1)/(case7_19.q^2)+1) (gapQ case7_19 42) 30 81 121 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_42_GL0h1_2 gap7_19_42_GL0h2_177

theorem gap7_19_42 : scanGap case7_19 42 = true := gap7_19_42_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_45_1_pl : PLift (scanGap1 case7_19 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_45_1 : scanGap1 case7_19 45 = true := gap7_19_45_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_45_2_pl : PLift (scanGap2 case7_19 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_45_2 : scanGap2 case7_19 45 = true := gap7_19_45_2_pl.down

theorem gap7_19_45 : scanGap case7_19 45 = true := powers_split gap7_19_45_1 gap7_19_45_2

theorem scan7_19 : ScanOK case7_19 := ⟨boot7_19, fun z hz => by
  simp only [case7_19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_2
  · exact gap7_19_5
  · exact gap7_19_6
  · exact gap7_19_14
  · exact gap7_19_15
  · exact gap7_19_18
  · exact gap7_19_42
  · exact gap7_19_45
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed7_19, scan7_19⟩, by simp⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro b q exp3 hn5b h7b hn11b hn13b hn17b h19b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b h7b hn11b hn13b hn17b h19b bound odd abundant primitive card)
