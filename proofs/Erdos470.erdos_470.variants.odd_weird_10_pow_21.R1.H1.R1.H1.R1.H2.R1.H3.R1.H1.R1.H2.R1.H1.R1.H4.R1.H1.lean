import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
  v : ℕ
  gaps : List ℕ

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.v+1
  powers C.p cap 27 40 fun m s =>
  powers C.q cap m s fun m s =>
  powers C.v cap m s fun m s =>
    bootstrap 13365 48 8 (C.v+2) m s

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.v+1
  powers C.p cap 27 40 fun m s =>
  powers C.q cap m s fun m s =>
  powers C.v cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.v+2) m s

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

def bootBody3 (C : Case) (m s : ℕ) : Bool :=
  bootstrap 13365 48 8 (C.v+2) m s

def bootV3 (C : Case) (m s : ℕ) : Bool :=
  powers C.v ((10^21-1)/C.v+1) m s (bootBody3 C)

def bootQ3 (C : Case) (m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.v+1) m s (bootV3 C)

def gapBody3 (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.v+2) m s

def gapV3 (C : Case) (z m s : ℕ) : Bool :=
  powers C.v ((10^21-1)/C.v+1) m s (gapBody3 C z)

def gapQ3 (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.v+1) m s (gapV3 C z)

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
def Case.base (C : Case) := 27*C.p*C.q*C.v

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
  lower : 7 ≤ C.p ∧ 19 ≤ C.q ∧ 23 ≤ C.v
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q,C.v], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.v+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q,C.v], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 19 ≤ C.q ∧ 23 ≤ C.v) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q,C.v], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.v+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q,C.v], bankOK ((L++D).take 14) C.base p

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
    (mem : p ∈ [3,C.p,C.q,C.v]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2.1
    have vl := hm.lower.2.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · calc 36 * 3 ≤ 27 * 7 * 19 * 23 := by decide
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.p ≤ 27 * C.p * 19 * 23 := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.q ≤ 27 * 7 * C.q * 23 := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.v ≤ 27 * 7 * 19 * C.v := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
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
    (hp : p.Prime) (pl : C.v+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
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

def case7_19_23 : Case := ⟨7,19,23,[2, 5, 6, 14, 15, 18]⟩
def case7_19_29 : Case := ⟨7,19,29,[2, 5, 6, 14, 15, 18]⟩
def case7_19_31 : Case := ⟨7,19,31,[2, 5, 6, 14, 15, 18, 45]⟩
def case7_19_37 : Case := ⟨7,19,37,[2, 5, 6, 14, 15, 18, 42]⟩
def case7_19_41 : Case := ⟨7,19,41,[2, 5, 6, 14, 15, 18]⟩
def case7_19_43 : Case := ⟨7,19,43,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_19_47 : Case := ⟨7,19,47,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_19_53 : Case := ⟨7,19,53,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_19_59 : Case := ⟨7,19,59,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_19_61 : Case := ⟨7,19,61,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_19_67 : Case := ⟨7,19,67,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_19_71 : Case := ⟨7,19,71,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def casesList := [case7_19_23, case7_19_29, case7_19_31, case7_19_37, case7_19_41, case7_19_43, case7_19_47, case7_19_53, case7_19_59, case7_19_61, case7_19_67, case7_19_71]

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
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.v+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap 13365 48 i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2.2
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

def possibleTriple (a b c d : ℕ) := ∃ r ∈ List.range 12, 1 ≤ r ∧
    a*b*c*pMin d r ≤ 37037037037037037037 ∧
    27*((a-1)*(b-1)*(c-1)*pDen d r) < 20*(a*b*c*pNum d r)

instance (a b c d : ℕ) : Decidable (possibleTriple a b c d) := by unfold possibleTriple; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem window3 {p q v i j k : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (vp : v.Prime) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (len : 1 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::(v,k)::xs))
    (cap : number ((p,i)::(q,j)::(v,k)::xs) ≤ 37037037037037037037)
    (hi : 27*number ((p,i)::(q,j)::(v,k)::xs) < 20*divisorSum ((p,i)::(q,j)::(v,k)::xs))
    {a b c d : ℕ} (ap : 1 < a) (aq : 1 < b) (av : 1 < c) (ad : 1 < d)
    (pl : a ≤ p) (ql : b ≤ q) (vl : c ≤ v) (fit : TailFits d xs) : possibleTriple a b c d := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*(v^k*number xs)) ≤ _ at cap
    rw [← mul_assoc, ← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (vl.trans (Nat.le_self_pow kp.ne' v))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::(v,k)::xs
  have low : (27:ℚ)/20 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 20]; exact hi : 27*number ys < divisorSum ys*20)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (mul_le_mul ((index_le_limitingIndex (e:=k) vp.one_lt).trans (limitingIndex_antitone av vl))
        (prod_le_pCeil ad fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg av))
      (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs))) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, ← mul_assoc, pCeil_eq ad] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(c-1)*↑(pDen d xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (by omega : 0<c-1)) (pDen_pos ad xs.length)
  have ub : (27:ℚ)/20 < (↑a*↑b*↑c*↑(pNum d xs.length))/(↑(a-1)*↑(b-1)*↑(c-1)*↑(pDen d xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),Nat.cast_sub (by omega : 1≤c),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (20:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def candidates3_pl : PLift (∀ v ∈ List.range 73, 23 ≤ v → v.Prime →
    possibleTriple 7 19 v (v+2) →
    ∃ C ∈ casesList, 7 = C.p ∧ 19 = C.q ∧ v = C.v) := ⟨by decide +kernel⟩

theorem candidates3 : ∀ v ∈ List.range 73, 23 ≤ v → v.Prime →
    possibleTriple 7 19 v (v+2) →
    ∃ C ∈ casesList, 7 = C.p ∧ 19 = C.q ∧ v = C.v := candidates3_pl.down

theorem chooseCase3 {p q v : ℕ} (hp_eq : p = 7) (hq_eq : q = 19) (qv : q+2 ≤ v) (vp : v.Prime)
    (poss : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ v → d ≤ v+2 → possibleTriple a b c d) :
    ∃ C ∈ casesList, p = C.p ∧ q = C.q ∧ v = C.v := by
  subst hp_eq; subst hq_eq
  have vl : 23 ≤ v := by
    have : v ≠ 21 := fun h => by subst h; exact absurd vp (by decide)
    have : v ≠ 22 := fun h => by subst h; exact absurd vp (by decide)
    omega
  have vu : v < 73 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 7 19 73 75)
      (poss 7 19 73 75 (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl bad (by omega))
  exact candidates3 v (List.mem_range.mpr vu) vl vp
    (poss 7 19 v _ (by decide) (by decide) (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl)

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => rw [powerSum_succ_mul,pow_succ]; omega

theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : n.factorization 3 = 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 37037037037037037037 ∧ 27*number xs < 20*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a3 : a = 3 := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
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
  have powRel : 3^a=3*3^(a-1) := by rw [←pow_succ']; congr 1; omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by rw [nEq,powRel]; dsimp [d,number_cons]; ring
  have proper : d∈n.properDivisors := by rw [Nat.mem_properDivisors,nPrev]; exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have low : 27*number xs<20*divisorSum xs := by
    rw [a3] at abundant
    rw [show powerSum 3 3 = 40 by decide, show 3^3 = 27 by decide] at abundant
    omega
  have powCap : 27 ≤ 3^a := by rw [a3]; decide
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift3 {C : Case} {i j k : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime) (vp : C.v.Prime)
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k) : Scaled C (27*C.p^i*C.q^j*C.v^k) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos) vp.pos
  have sp := lift_powers (dvd_refl _) bp hm.seed pp (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_right C.base (C.p^(i-1))) (Nat.mul_pos bp (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have sv := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (C.p^(i-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (pow_pos pp.pos _)) (pow_pos qp.pos _)) sq vp
    (small_reserve hm vp (by simp)) (k-1)
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  have ev : C.v^k=C.v*C.v^(k-1) := by rw [←pow_succ',show k-1+1=k by omega]
  rw [ep,eq,ev]
  unfold Case.base at sv
  convert sv using 1
  ring

theorem scan_extract3 {C : Case} {i j k : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (lt : 27*C.p^i*C.q^j*C.v^k*C.v < 10^21) :
    let m := 27*C.p^i*C.q^j*C.v^k
    let s := 40*powerSum C.p i*powerSum C.q j*powerSum C.v k
    bootstrap 13365 48 8 (C.v+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 1 (C.v+2) m s = true := by
  obtain ⟨pl,ql,vl⟩ := hm.lower
  have cap : (10^21-1)/C.v+1≤10^21 := by have := Nat.div_le_self (10^21-1) C.v; omega
  have small : 27*C.p^i*C.q^j*C.v^k < (10^21-1)/C.v+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0<C.v)).mpr (by omega))
  have pq : 0<C.q^j := by positivity
  have pv : 0<C.v^k := by positivity
  have b1 := powers_sound (by omega : 5 ≤ C.p) ip (by decide : 0 < 27) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pq pv)).trans_lt (by rw [← Nat.mul_assoc]; exact small)) ok.1
  have b2 := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pv).trans_lt small) b1
  have b3 := powers_sound (by omega : 5 ≤ C.v) kp (by positivity) cap small b2
  refine ⟨b3,?_⟩
  intro z hz mod4 dvd
  have g1 := powers_sound (by omega : 5 ≤ C.p) ip (by decide : 0 < 27) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pq pv)).trans_lt (by rw [← Nat.mul_assoc]; exact small)) (ok.2 z hz)
  have g2 := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pv).trans_lt small) g1
  have x := powers_sound (by omega : 5 ≤ C.v) kp (by positivity) cap small g2
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case3 {C : Case} {i j k t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime) (vp : C.v.Prime)
    (pq : C.p + 2 ≤ C.q) (qv : C.q + 2 ≤ C.v) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (fit : TailFits (C.v + 2) ((t, e) :: xs)) (rep : LastSingle ((t, e) :: xs))
    (lu : xs.length + 1 ≤ 12) (zp : 0 < z) (odd : Odd (27 * C.p ^ i * C.q ^ j * C.v ^ k * number ((t, e) :: xs))) :
    let m := 27*C.p^i*C.q^j*C.v^k
    let s := 40*powerSum C.p i*powerSum C.q j*powerSum C.v k
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql,vl⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.v+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h3 := h.extend (j:=3) le_rfl Nat.prime_three
    have hp := h3.extend (j:=i) (by omega : 3+2≤C.p) pp
    have hq := hp.extend (j:=j) pq qp
    have hv := hq.extend (j:=k) qv vp
    simpa only [one_mul, show (3^3 : ℕ) = 27 by decide, show powerSum 3 3 = 40 by decide] using hv
  have cap : m*C.v < 10^21 := by
    have lb := fit.1
    have pc : C.v ≤ number ((t,e)::xs) :=
      (by omega : C.v ≤ t).trans ((Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract3 hm scanOK ip jp kp cap
  have init := first_lift3 hm pp qp vp ip jp kp
  have enough : 220000000000 ≤ m*9^8 := by
    have h : 82593 ≤ m := by
      dsimp only [m]
      calc 82593 = 27 * 7 * 19 * 23 := by decide
        _ ≤ 27 * C.p^i * C.q^j * C.v^k := by
          have := pl.trans (Nat.le_self_pow ip.ne' _)
          have := ql.trans (Nat.le_self_pow jp.ne' _)
          have := vl.trans (Nat.le_self_pow kp.ne' _)
          gcongr
    omega
  have ab : 2*n<s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z<s := by
    have p1 : 40*7 ≤ 40*powerSum C.p i := Nat.mul_le_mul_left 40 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p2 : 40*7*19 ≤ 40*powerSum C.p i*powerSum C.q j := Nat.mul_le_mul p1 ((ql.trans (Nat.le_self_pow jp.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (40*powerSum C.p i*powerSum C.q j) (sPos vp.pos k)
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
    obtain ⟨v',hv'⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u',hu'⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) (by omega) (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case3 (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q v t i j k e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 3)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(v,k)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(v,k)::(t,e)::xs)) (hp_eq : p = 7) (hq_eq : q = 19) (rep : LastSingle ((t,e)::xs)) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim aeq coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have fit7 : TailFits 7 ((p,i)::(q,j)::(v,k)::(t,e)::xs) := ⟨by omega, fit.2⟩
    have ub := pMin_le fit7
    have ld : 15 ≤ ((p,i)::(q,j)::(v,k)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1≤7) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 7 15 ≤ 37037037037037037037) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,qv,_,vp,_,kp,tl⟩ := fit
  have poss : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ v → d ≤ v+2 → possibleTriple a b c d := by
    intro a b c d ha' hb' hc' hd' ap bq cv dv
    exact window3 (xs:=(t,e)::xs) pp qp vp ip jp kp (by simp) lu positive cap high ha' hb' hc' hd' ap bq cv
      ⟨dv.trans tl.1,tl.2⟩
  obtain ⟨C,mem,rfl,rfl,rfl⟩ := chooseCase3 hp_eq hq_eq qv vp poss
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=27*C.p^i*C.q^j*C.v^k*number ((t,e)::xs) := by
    rw [aeq, show (3^3 : ℕ) = 27 by decide] at ne
    simpa only [number_cons,mul_assoc] using ne
  have r := apply_case3 hm hc pp qp vp pq qv ip jp kp tl rep (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq, show powerSum 3 3 = 40 by decide]; simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (hn5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hn17b : ¬ 17 ∣ b) (h19b : 19 ∣ b)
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
  obtain _|⟨⟨w,m'⟩,xs⟩ := xs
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
    have h7mem : (7, n.factorization 7) ∈ (p, i) :: (v, l) :: (w, m') :: (t, e) :: ys := by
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
      have : p ≠ 5 := fun h => h5n (h ▸ hpdvd)
      clear h7b; omega
  have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
  have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; linarith
  have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) (by simp)
  have htq : t ≤ q := xmax (t, e) (by simp)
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
  have hv_eq : v = 19 := by
    have hvn : 19 ∣ n := dvd_mul_of_dvd_left h19b _
    have hvmem : (19, n.factorization 19) ∈ (v, l) :: (w, m') :: (t, e) :: ys := by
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
  exact select_case3 certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_23_pl : PLift (Seeded case7_19_23) := ⟨
  start (g:=18) (k:=41) (n:=22481) (last:=21)
    (L:=[1, 3, 7, 9, 19, 21]) (D:=[23, 27, 57, 63, 69, 133, 161, 171, 189, 207, 399, 437, 483, 513, 621, 1197, 1311, 1449, 3059, 3591, 3933, 4347]) (by decide +kernel)⟩
theorem seed7_19_23 : Seeded case7_19_23 := seed7_19_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 82593 153600) 6 25 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_bo_8 : testOdd (bootStepPred 13365 48 7 82593 153600) 6 25 = true := boot7_19_23_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 82593 153600) 15 37 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_bo_9 : testOdd (bootStepPred 13365 48 7 82593 153600) 15 37 = true := boot7_19_23_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_bo_10_pl : PLift (testOdd (bootStepPred 13365 48 7 82593 153600) 19 67 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_bo_10 : testOdd (bootStepPred 13365 48 7 82593 153600) 19 67 = true := boot7_19_23_bo_10_pl.down

theorem boot7_19_23_bc_11 : testOdd (bootStepPred 13365 48 7 82593 153600) 21 25 = true := testOdd_split_eq (by decide) (by decide) boot7_19_23_bo_8 boot7_19_23_bo_9

theorem boot7_19_23_bc_12 : testOdd (bootStepPred 13365 48 7 82593 153600) 40 25 = true := testOdd_split_eq (by decide) (by decide) boot7_19_23_bc_11 boot7_19_23_bo_10

theorem boot7_19_23_b8_7 : bootstrap 13365 48 8 (case7_19_23.v+2) 82593 153600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_23_bc_12

theorem boot7_19_23_BL2h1_6 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 82593 || (bootBody3 case7_19_23) 82593 153600) = true := or_right_true boot7_19_23_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_BL2h2_13_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (bootBody3 case7_19_23) 29 82593 153600 6400 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_BL2h2_13 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (bootBody3 case7_19_23) 29 82593 153600 6400 = true := boot7_19_23_BL2h2_13_pl.down

theorem boot7_19_23_BL2_5 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (bootBody3 case7_19_23) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_23_BL2h1_6 boot7_19_23_BL2h2_13

theorem boot7_19_23_BL1h1_4 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 3591 || (bootV3 case7_19_23) 3591 6400) = true := or_right_true boot7_19_23_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_BL1h2_14_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (bootV3 case7_19_23) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_BL1h2_14 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (bootV3 case7_19_23) 29 3591 6400 320 = true := boot7_19_23_BL1h2_14_pl.down

theorem boot7_19_23_BL1_3 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (bootV3 case7_19_23) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_23_BL1h1_4 boot7_19_23_BL1h2_14

theorem boot7_19_23_BL0h1_2 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 189 || (bootQ3 case7_19_23) 189 320) = true := or_right_true boot7_19_23_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_bo_22_pl : PLift (testOdd (bootStepPred 13365 48 7 578151 1094400) 12 25 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_bo_22 : testOdd (bootStepPred 13365 48 7 578151 1094400) 12 25 = true := boot7_19_23_bo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_bo_23_pl : PLift (testOdd (bootStepPred 13365 48 7 578151 1094400) 42 49 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_bo_23 : testOdd (bootStepPred 13365 48 7 578151 1094400) 42 49 = true := boot7_19_23_bo_23_pl.down

theorem boot7_19_23_bc_24 : testOdd (bootStepPred 13365 48 7 578151 1094400) 54 25 = true := testOdd_split_eq (by decide) (by decide) boot7_19_23_bo_22 boot7_19_23_bo_23

theorem boot7_19_23_b8_21 : bootstrap 13365 48 8 (case7_19_23.v+2) 578151 1094400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_23_bc_24

theorem boot7_19_23_BL2h1_20 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 578151 || (bootBody3 case7_19_23) 578151 1094400) = true := or_right_true boot7_19_23_b8_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_BL2h2_25_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (bootBody3 case7_19_23) 29 578151 1094400 45600 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_BL2h2_25 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (bootBody3 case7_19_23) 29 578151 1094400 45600 = true := boot7_19_23_BL2h2_25_pl.down

theorem boot7_19_23_BL2_19 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (bootBody3 case7_19_23) 30 25137 45600 45600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_23_BL2h1_20 boot7_19_23_BL2h2_25

theorem boot7_19_23_BL1h1_18 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 25137 || (bootV3 case7_19_23) 25137 45600) = true := or_right_true boot7_19_23_BL2_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_BL1h2_26_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (bootV3 case7_19_23) 29 25137 45600 2280 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_BL1h2_26 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (bootV3 case7_19_23) 29 25137 45600 2280 = true := boot7_19_23_BL1h2_26_pl.down

theorem boot7_19_23_BL1_17 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (bootV3 case7_19_23) 30 1323 2280 2280 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_23_BL1h1_18 boot7_19_23_BL1h2_26

theorem boot7_19_23_BL0h1_16 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (bootQ3 case7_19_23) 1323 2280) = true := or_right_true boot7_19_23_BL1_17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_23_BL0h2_27_pl : PLift (powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (bootQ3 case7_19_23) 28 1323 2280 40 = true) := ⟨by decide +kernel⟩
theorem boot7_19_23_BL0h2_27 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (bootQ3 case7_19_23) 28 1323 2280 40 = true := boot7_19_23_BL0h2_27_pl.down

theorem boot7_19_23_BL0h2_15 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (bootQ3 case7_19_23) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_23_BL0h1_16 boot7_19_23_BL0h2_27

theorem boot7_19_23_btop_1 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (bootQ3 case7_19_23) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_23_BL0h1_2 boot7_19_23_BL0h2_15

theorem boot7_19_23 : scanBoot case7_19_23 = true := boot7_19_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_2_pl : PLift (scanGap case7_19_23 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_2 : scanGap case7_19_23 2 = true := gap7_19_23_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_5_pl : PLift (scanGap case7_19_23 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_5 : scanGap case7_19_23 5 = true := gap7_19_23_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_8_pl : PLift (testOdd (walkStepPred 6 11 1 82593 153600) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_8 : testOdd (walkStepPred 6 11 1 82593 153600) 3 25 = true := gap7_19_23_6_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_13_pl : PLift (testOdd (walkStepPred 6 10 0 2560383 4915200) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_13 : testOdd (walkStepPred 6 10 0 2560383 4915200) 8 33 = true := gap7_19_23_6_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_14_pl : PLift (testOdd (walkStepPred 6 10 0 2560383 4915200) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_14 : testOdd (walkStepPred 6 10 0 2560383 4915200) 9 49 = true := gap7_19_23_6_wo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_15_pl : PLift (testOdd (walkStepPred 6 10 0 2560383 4915200) 42 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_15 : testOdd (walkStepPred 6 10 0 2560383 4915200) 42 67 = true := gap7_19_23_6_wo_15_pl.down

theorem gap7_19_23_6_wc_16 : testOdd (walkStepPred 6 10 0 2560383 4915200) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wo_13 gap7_19_23_6_wo_14

theorem gap7_19_23_6_wc_17 : testOdd (walkStepPred 6 10 0 2560383 4915200) 59 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_16 gap7_19_23_6_wo_15

theorem gap7_19_23_6_wk_12 : walk 6 11 0 (31+2) 2560383 4915200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_6_wc_17

theorem gap7_19_23_6_wh1_11 : (Nat.ble ((10^21-1)/31+1) 2560383 || walk 6 11 0 (31+2) 2560383 4915200) = true := or_right_true gap7_19_23_6_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wh2_18_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 29 2560383 4915200 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wh2_18 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 29 2560383 4915200 153600 = true := gap7_19_23_6_wh2_18_pl.down

theorem gap7_19_23_6_wp31_10 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_wh1_11 gap7_19_23_6_wh2_18

theorem gap7_19_23_6_wo_9 : testOdd (walkStepPred 6 11 1 82593 153600) 1 31 = true := testOdd_one (or_right_true gap7_19_23_6_wp31_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_19_pl : PLift (testOdd (walkStepPred 6 11 1 82593 153600) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_19 : testOdd (walkStepPred 6 11 1 82593 153600) 5 33 = true := gap7_19_23_6_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_24_pl : PLift (testOdd (walkStepPred 6 10 0 3551499 6758400) 17 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_24 : testOdd (walkStepPred 6 10 0 3551499 6758400) 17 45 = true := gap7_19_23_6_wo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_25_pl : PLift (testOdd (walkStepPred 6 10 0 3551499 6758400) 24 79 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_25 : testOdd (walkStepPred 6 10 0 3551499 6758400) 24 79 = true := gap7_19_23_6_wo_25_pl.down

theorem gap7_19_23_6_wc_26 : testOdd (walkStepPred 6 10 0 3551499 6758400) 41 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wo_24 gap7_19_23_6_wo_25

theorem gap7_19_23_6_wk_23 : walk 6 11 0 (43+2) 3551499 6758400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_6_wc_26

theorem gap7_19_23_6_wh1_22 : (Nat.ble ((10^21-1)/43+1) 3551499 || walk 6 11 0 (43+2) 3551499 6758400) = true := or_right_true gap7_19_23_6_wk_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wh2_27_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 6 11 0 (43+2)) 29 3551499 6758400 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wh2_27 : powLoop 43 ((10^21-1)/43+1) (walk 6 11 0 (43+2)) 29 3551499 6758400 153600 = true := gap7_19_23_6_wh2_27_pl.down

theorem gap7_19_23_6_wp43_21 : powLoop 43 ((10^21-1)/43+1) (walk 6 11 0 (43+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_wh1_22 gap7_19_23_6_wh2_27

theorem gap7_19_23_6_wo_20 : testOdd (walkStepPred 6 11 1 82593 153600) 1 43 = true := testOdd_one (or_right_true gap7_19_23_6_wp43_21)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_28_pl : PLift (testOdd (walkStepPred 6 11 1 82593 153600) 8 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_28 : testOdd (walkStepPred 6 11 1 82593 153600) 8 45 = true := gap7_19_23_6_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_29_pl : PLift (testOdd (walkStepPred 6 11 1 82593 153600) 22 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_29 : testOdd (walkStepPred 6 11 1 82593 153600) 22 61 = true := gap7_19_23_6_wo_29_pl.down

theorem gap7_19_23_6_wc_30 : testOdd (walkStepPred 6 11 1 82593 153600) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wo_8 gap7_19_23_6_wo_9

theorem gap7_19_23_6_wc_31 : testOdd (walkStepPred 6 11 1 82593 153600) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_30 gap7_19_23_6_wo_19

theorem gap7_19_23_6_wc_32 : testOdd (walkStepPred 6 11 1 82593 153600) 10 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_31 gap7_19_23_6_wo_20

theorem gap7_19_23_6_wc_33 : testOdd (walkStepPred 6 11 1 82593 153600) 18 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_32 gap7_19_23_6_wo_28

theorem gap7_19_23_6_wc_34 : testOdd (walkStepPred 6 11 1 82593 153600) 40 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_33 gap7_19_23_6_wo_29

theorem gap7_19_23_6_w12_7 : walk 6 12 1 (case7_19_23.v+2) 82593 153600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_6_wc_34

theorem gap7_19_23_6_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 82593 || (gapBody3 case7_19_23 6) 82593 153600) = true := or_right_true (or_right_true gap7_19_23_6_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL2h2_35_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 29 82593 153600 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL2h2_35 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 29 82593 153600 6400 = true := gap7_19_23_6_GL2h2_35_pl.down

theorem gap7_19_23_6_GL2_5 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL2h1_6 gap7_19_23_6_GL2h2_35

theorem gap7_19_23_6_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 3591 || (gapV3 case7_19_23 6) 3591 6400) = true := or_right_true gap7_19_23_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL1h2_36_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL1h2_36 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 29 3591 6400 320 = true := gap7_19_23_6_GL1h2_36_pl.down

theorem gap7_19_23_6_GL1_3 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL1h1_4 gap7_19_23_6_GL1h2_36

theorem gap7_19_23_6_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 189 || (gapQ3 case7_19_23 6) 189 320) = true := or_right_true gap7_19_23_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL0h1_38_pl : PLift ((Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (gapQ3 case7_19_23 6) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL0h1_38 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (gapQ3 case7_19_23 6) 1323 2280) = true := gap7_19_23_6_GL0h1_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_46_pl : PLift (testOdd (walkStepPred 6 11 1 4047057 7680000) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_46 : testOdd (walkStepPred 6 11 1 4047057 7680000) 3 25 = true := gap7_19_23_6_wo_46_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_51_pl : PLift (testOdd (walkStepPred 6 10 0 125458767 245760000) 72 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_51 : testOdd (walkStepPred 6 10 0 125458767 245760000) 72 49 = true := gap7_19_23_6_wo_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_52_pl : PLift (testOdd (walkStepPred 6 10 0 125458767 245760000) 26 193 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_52 : testOdd (walkStepPred 6 10 0 125458767 245760000) 26 193 = true := gap7_19_23_6_wo_52_pl.down

theorem gap7_19_23_6_wc_53 : testOdd (walkStepPred 6 10 0 125458767 245760000) 98 49 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wo_51 gap7_19_23_6_wo_52

theorem gap7_19_23_6_wk_50 : walk 6 11 0 (31+2) 125458767 245760000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_6_wc_53

theorem gap7_19_23_6_wh1_49 : (Nat.ble ((10^21-1)/31+1) 125458767 || walk 6 11 0 (31+2) 125458767 245760000) = true := or_right_true gap7_19_23_6_wk_50

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wh2_54_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 29 125458767 245760000 7680000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wh2_54 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 29 125458767 245760000 7680000 = true := gap7_19_23_6_wh2_54_pl.down

theorem gap7_19_23_6_wp31_48 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 30 4047057 7680000 7680000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_wh1_49 gap7_19_23_6_wh2_54

theorem gap7_19_23_6_wo_47 : testOdd (walkStepPred 6 11 1 4047057 7680000) 1 31 = true := testOdd_one (or_right_true gap7_19_23_6_wp31_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_55_pl : PLift (testOdd (walkStepPred 6 11 1 4047057 7680000) 14 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_55 : testOdd (walkStepPred 6 11 1 4047057 7680000) 14 33 = true := gap7_19_23_6_wo_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_wo_56_pl : PLift (testOdd (walkStepPred 6 11 1 4047057 7680000) 30 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_wo_56 : testOdd (walkStepPred 6 11 1 4047057 7680000) 30 61 = true := gap7_19_23_6_wo_56_pl.down

theorem gap7_19_23_6_wc_57 : testOdd (walkStepPred 6 11 1 4047057 7680000) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wo_46 gap7_19_23_6_wo_47

theorem gap7_19_23_6_wc_58 : testOdd (walkStepPred 6 11 1 4047057 7680000) 18 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_57 gap7_19_23_6_wo_55

theorem gap7_19_23_6_wc_59 : testOdd (walkStepPred 6 11 1 4047057 7680000) 48 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_6_wc_58 gap7_19_23_6_wo_56

theorem gap7_19_23_6_w12_45 : walk 6 12 1 (case7_19_23.v+2) 4047057 7680000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_6_wc_59

theorem gap7_19_23_6_GL2h1_44 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 4047057 || (gapBody3 case7_19_23 6) 4047057 7680000) = true := or_right_true (or_right_true gap7_19_23_6_w12_45)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL2h2_60_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 29 4047057 7680000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL2h2_60 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 29 4047057 7680000 320000 = true := gap7_19_23_6_GL2h2_60_pl.down

theorem gap7_19_23_6_GL2_43 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL2h1_44 gap7_19_23_6_GL2h2_60

theorem gap7_19_23_6_GL1h1_42 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 175959 || (gapV3 case7_19_23 6) 175959 320000) = true := or_right_true gap7_19_23_6_GL2_43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL1h2_61_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL1h2_61 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 29 175959 320000 16000 = true := gap7_19_23_6_GL1h2_61_pl.down

theorem gap7_19_23_6_GL1_41 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL1h1_42 gap7_19_23_6_GL1h2_61

theorem gap7_19_23_6_GL0h1_40 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 9261 || (gapQ3 case7_19_23 6) 9261 16000) = true := or_right_true gap7_19_23_6_GL1_41

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL2h1_67_pl : PLift ((Nat.ble ((10^21-1)/case7_19_23.v+1) 28329399 || (gapBody3 case7_19_23 6) 28329399 53779200) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL2h1_67 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 28329399 || (gapBody3 case7_19_23 6) 28329399 53779200) = true := gap7_19_23_6_GL2h1_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL2h2_68_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 29 28329399 53779200 2240800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL2h2_68 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 29 28329399 53779200 2240800 = true := gap7_19_23_6_GL2h2_68_pl.down

theorem gap7_19_23_6_GL2_66 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 6) 30 1231713 2240800 2240800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL2h1_67 gap7_19_23_6_GL2h2_68

theorem gap7_19_23_6_GL1h1_65 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1231713 || (gapV3 case7_19_23 6) 1231713 2240800) = true := or_right_true gap7_19_23_6_GL2_66

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL1h2_69_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 29 1231713 2240800 112040 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL1h2_69 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 29 1231713 2240800 112040 = true := gap7_19_23_6_GL1h2_69_pl.down

theorem gap7_19_23_6_GL1_64 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 6) 30 64827 112040 112040 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL1h1_65 gap7_19_23_6_GL1h2_69

theorem gap7_19_23_6_GL0h1_63 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 64827 || (gapQ3 case7_19_23 6) 64827 112040) = true := or_right_true gap7_19_23_6_GL1_64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_6_GL0h2_70_pl : PLift (powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 6) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_6_GL0h2_70 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 6) 26 64827 112040 40 = true := gap7_19_23_6_GL0h2_70_pl.down

theorem gap7_19_23_6_GL0h2_62 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 6) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL0h1_63 gap7_19_23_6_GL0h2_70

theorem gap7_19_23_6_GL0h2_39 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 6) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL0h1_40 gap7_19_23_6_GL0h2_62

theorem gap7_19_23_6_GL0h2_37 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 6) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL0h1_38 gap7_19_23_6_GL0h2_39

theorem gap7_19_23_6_gtop_1 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_6_GL0h1_2 gap7_19_23_6_GL0h2_37

theorem gap7_19_23_6 : scanGap case7_19_23 6 = true := gap7_19_23_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_GL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case7_19_23.v+1) 82593 || (gapBody3 case7_19_23 14) 82593 153600) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 82593 || (gapBody3 case7_19_23 14) 82593 153600) = true := gap7_19_23_14_GL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_wo_10_pl : PLift (testOdd (walkStepPred 14 11 1 1899639 3539200) 8 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_wo_10 : testOdd (walkStepPred 14 11 1 1899639 3539200) 8 25 = true := gap7_19_23_14_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_wo_11_pl : PLift (testOdd (walkStepPred 14 11 1 1899639 3539200) 32 41 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_wo_11 : testOdd (walkStepPred 14 11 1 1899639 3539200) 32 41 = true := gap7_19_23_14_wo_11_pl.down

theorem gap7_19_23_14_wc_12 : testOdd (walkStepPred 14 11 1 1899639 3539200) 40 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_14_wo_10 gap7_19_23_14_wo_11

theorem gap7_19_23_14_w12_9 : walk 14 12 1 (case7_19_23.v+2) 1899639 3539200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_14_wc_12

theorem gap7_19_23_14_GL2h1_8 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1899639 || (gapBody3 case7_19_23 14) 1899639 3539200) = true := or_right_true (or_right_true gap7_19_23_14_w12_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_GL2h2_13_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 14) 28 1899639 3539200 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_GL2h2_13 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 14) 28 1899639 3539200 6400 = true := gap7_19_23_14_GL2h2_13_pl.down

theorem gap7_19_23_14_GL2h2_7 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 14) 29 82593 153600 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_14_GL2h1_8 gap7_19_23_14_GL2h2_13

theorem gap7_19_23_14_GL2_5 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 14) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_14_GL2h1_6 gap7_19_23_14_GL2h2_7

theorem gap7_19_23_14_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 3591 || (gapV3 case7_19_23 14) 3591 6400) = true := or_right_true gap7_19_23_14_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_GL1h2_14_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 14) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_GL1h2_14 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 14) 29 3591 6400 320 = true := gap7_19_23_14_GL1h2_14_pl.down

theorem gap7_19_23_14_GL1_3 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 14) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_14_GL1h1_4 gap7_19_23_14_GL1h2_14

theorem gap7_19_23_14_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 189 || (gapQ3 case7_19_23 14) 189 320) = true := or_right_true gap7_19_23_14_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (gapQ3 case7_19_23 14) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (gapQ3 case7_19_23 14) 1323 2280) = true := gap7_19_23_14_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_GL0h1_18_pl : PLift ((Nat.ble ((10^21-1)/case7_19_23.v+1) 9261 || (gapQ3 case7_19_23 14) 9261 16000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_GL0h1_18 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 9261 || (gapQ3 case7_19_23 14) 9261 16000) = true := gap7_19_23_14_GL0h1_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_14_GL0h2_19_pl : PLift (powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 14) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_14_GL0h2_19 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 14) 27 9261 16000 40 = true := gap7_19_23_14_GL0h2_19_pl.down

theorem gap7_19_23_14_GL0h2_17 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 14) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_14_GL0h1_18 gap7_19_23_14_GL0h2_19

theorem gap7_19_23_14_GL0h2_15 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 14) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_14_GL0h1_16 gap7_19_23_14_GL0h2_17

theorem gap7_19_23_14_gtop_1 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 14) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_14_GL0h1_2 gap7_19_23_14_GL0h2_15

theorem gap7_19_23_14 : scanGap case7_19_23 14 = true := gap7_19_23_14_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_15_pl : PLift (scanGap case7_19_23 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_15 : scanGap case7_19_23 15 = true := gap7_19_23_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 82593 153600) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_8 : testOdd (walkStepPred 18 11 1 82593 153600) 2 25 = true := gap7_19_23_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_17_pl : PLift (testOdd (walkStepPred 18 9 0 74251107 147456000) 49 141 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_17 : testOdd (walkStepPred 18 9 0 74251107 147456000) 49 141 = true := gap7_19_23_18_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_18_pl : PLift (testOdd (walkStepPred 18 9 0 74251107 147456000) 165 239 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_18 : testOdd (walkStepPred 18 9 0 74251107 147456000) 165 239 = true := gap7_19_23_18_wo_18_pl.down

theorem gap7_19_23_18_wc_19 : testOdd (walkStepPred 18 9 0 74251107 147456000) 214 141 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_17 gap7_19_23_18_wo_18

theorem gap7_19_23_18_wk_16 : walk 18 10 0 (31+2) 74251107 147456000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_19

theorem gap7_19_23_18_wh1_15 : (Nat.ble ((10^21-1)/31+1) 74251107 || walk 18 10 0 (31+2) 74251107 147456000) = true := or_right_true gap7_19_23_18_wk_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_20_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 74251107 147456000 4608000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_20 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 74251107 147456000 4608000 = true := gap7_19_23_18_wh2_20_pl.down

theorem gap7_19_23_18_wp31_14 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 2395197 4608000 4608000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_15 gap7_19_23_18_wh2_20

theorem gap7_19_23_18_wo_13 : testOdd (walkStepPred 18 10 0 2395197 4608000) 1 31 = true := testOdd_one (or_right_true gap7_19_23_18_wp31_14)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_21_pl : PLift (testOdd (walkStepPred 18 10 0 2395197 4608000) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_21 : testOdd (walkStepPred 18 10 0 2395197 4608000) 5 33 = true := gap7_19_23_18_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_26_pl : PLift (testOdd (walkStepPred 18 9 0 102993471 202752000) 65 63 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_26 : testOdd (walkStepPred 18 9 0 102993471 202752000) 65 63 = true := gap7_19_23_18_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_27_pl : PLift (testOdd (walkStepPred 18 9 0 102993471 202752000) 64 193 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_27 : testOdd (walkStepPred 18 9 0 102993471 202752000) 64 193 = true := gap7_19_23_18_wo_27_pl.down

theorem gap7_19_23_18_wc_28 : testOdd (walkStepPred 18 9 0 102993471 202752000) 129 63 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_26 gap7_19_23_18_wo_27

theorem gap7_19_23_18_wk_25 : walk 18 10 0 (43+2) 102993471 202752000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_28

theorem gap7_19_23_18_wh1_24 : (Nat.ble ((10^21-1)/43+1) 102993471 || walk 18 10 0 (43+2) 102993471 202752000) = true := or_right_true gap7_19_23_18_wk_25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_29_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 102993471 202752000 4608000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_29 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 102993471 202752000 4608000 = true := gap7_19_23_18_wh2_29_pl.down

theorem gap7_19_23_18_wp43_23 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 30 2395197 4608000 4608000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_24 gap7_19_23_18_wh2_29

theorem gap7_19_23_18_wo_22 : testOdd (walkStepPred 18 10 0 2395197 4608000) 1 43 = true := testOdd_one (or_right_true gap7_19_23_18_wp43_23)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_30_pl : PLift (testOdd (walkStepPred 18 10 0 2395197 4608000) 7 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_30 : testOdd (walkStepPred 18 10 0 2395197 4608000) 7 45 = true := gap7_19_23_18_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_31_pl : PLift (testOdd (walkStepPred 18 10 0 2395197 4608000) 7 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_31 : testOdd (walkStepPred 18 10 0 2395197 4608000) 7 59 = true := gap7_19_23_18_wo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_32_pl : PLift (testOdd (walkStepPred 18 10 0 2395197 4608000) 45 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_32 : testOdd (walkStepPred 18 10 0 2395197 4608000) 45 73 = true := gap7_19_23_18_wo_32_pl.down

theorem gap7_19_23_18_wc_33 : testOdd (walkStepPred 18 10 0 2395197 4608000) 6 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_13 gap7_19_23_18_wo_21

theorem gap7_19_23_18_wc_34 : testOdd (walkStepPred 18 10 0 2395197 4608000) 7 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_33 gap7_19_23_18_wo_22

theorem gap7_19_23_18_wc_35 : testOdd (walkStepPred 18 10 0 2395197 4608000) 14 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_34 gap7_19_23_18_wo_30

theorem gap7_19_23_18_wc_36 : testOdd (walkStepPred 18 10 0 2395197 4608000) 21 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_35 gap7_19_23_18_wo_31

theorem gap7_19_23_18_wc_37 : testOdd (walkStepPred 18 10 0 2395197 4608000) 66 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_36 gap7_19_23_18_wo_32

theorem gap7_19_23_18_wk_12 : walk 18 11 0 (29+2) 2395197 4608000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_37

theorem gap7_19_23_18_wh1_11 : (Nat.ble ((10^21-1)/29+1) 2395197 || walk 18 11 0 (29+2) 2395197 4608000) = true := or_right_true gap7_19_23_18_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh1_39_pl : PLift ((Nat.ble ((10^21-1)/29+1) 69460713 || walk 18 11 0 (29+2) 69460713 133785600) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh1_39 : (Nat.ble ((10^21-1)/29+1) 69460713 || walk 18 11 0 (29+2) 69460713 133785600) = true := gap7_19_23_18_wh1_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_40_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 28 69460713 133785600 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_40 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 28 69460713 133785600 153600 = true := gap7_19_23_18_wh2_40_pl.down

theorem gap7_19_23_18_wh2_38 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 29 2395197 4608000 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_39 gap7_19_23_18_wh2_40

theorem gap7_19_23_18_wp29_10 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_11 gap7_19_23_18_wh2_38

theorem gap7_19_23_18_wo_9 : testOdd (walkStepPred 18 11 1 82593 153600) 1 29 = true := testOdd_one (or_right_true gap7_19_23_18_wp29_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_45_pl : PLift (testOdd (walkStepPred 18 10 0 2560383 4915200) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_45 : testOdd (walkStepPred 18 10 0 2560383 4915200) 5 33 = true := gap7_19_23_18_wo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_50_pl : PLift (testOdd (walkStepPred 18 9 0 110096469 216268800) 46 57 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_50 : testOdd (walkStepPred 18 9 0 110096469 216268800) 46 57 = true := gap7_19_23_18_wo_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_51_pl : PLift (testOdd (walkStepPred 18 9 0 110096469 216268800) 68 149 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_51 : testOdd (walkStepPred 18 9 0 110096469 216268800) 68 149 = true := gap7_19_23_18_wo_51_pl.down

theorem gap7_19_23_18_wc_52 : testOdd (walkStepPred 18 9 0 110096469 216268800) 114 57 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_50 gap7_19_23_18_wo_51

theorem gap7_19_23_18_wk_49 : walk 18 10 0 (43+2) 110096469 216268800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_52

theorem gap7_19_23_18_wh1_48 : (Nat.ble ((10^21-1)/43+1) 110096469 || walk 18 10 0 (43+2) 110096469 216268800) = true := or_right_true gap7_19_23_18_wk_49

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_53_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 110096469 216268800 4915200 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_53 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 110096469 216268800 4915200 = true := gap7_19_23_18_wh2_53_pl.down

theorem gap7_19_23_18_wp43_47 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 30 2560383 4915200 4915200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_48 gap7_19_23_18_wh2_53

theorem gap7_19_23_18_wo_46 : testOdd (walkStepPred 18 10 0 2560383 4915200) 1 43 = true := testOdd_one (or_right_true gap7_19_23_18_wp43_47)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_54_pl : PLift (testOdd (walkStepPred 18 10 0 2560383 4915200) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_54 : testOdd (walkStepPred 18 10 0 2560383 4915200) 2 45 = true := gap7_19_23_18_wo_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_59_pl : PLift (testOdd (walkStepPred 18 9 0 125458767 245760000) 72 51 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_59 : testOdd (walkStepPred 18 9 0 125458767 245760000) 72 51 = true := gap7_19_23_18_wo_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_60_pl : PLift (testOdd (walkStepPred 18 9 0 125458767 245760000) 25 195 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_60 : testOdd (walkStepPred 18 9 0 125458767 245760000) 25 195 = true := gap7_19_23_18_wo_60_pl.down

theorem gap7_19_23_18_wc_61 : testOdd (walkStepPred 18 9 0 125458767 245760000) 97 51 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_59 gap7_19_23_18_wo_60

theorem gap7_19_23_18_wk_58 : walk 18 10 0 (49+2) 125458767 245760000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_61

theorem gap7_19_23_18_wh1_57 : (Nat.ble ((10^21-1)/49+1) 125458767 || walk 18 10 0 (49+2) 125458767 245760000) = true := or_right_true gap7_19_23_18_wk_58

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_62_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 18 10 0 (49+2)) 29 125458767 245760000 4915200 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_62 : powLoop 49 ((10^21-1)/49+1) (walk 18 10 0 (49+2)) 29 125458767 245760000 4915200 = true := gap7_19_23_18_wh2_62_pl.down

theorem gap7_19_23_18_wp49_56 : powLoop 49 ((10^21-1)/49+1) (walk 18 10 0 (49+2)) 30 2560383 4915200 4915200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_57 gap7_19_23_18_wh2_62

theorem gap7_19_23_18_wo_55 : testOdd (walkStepPred 18 10 0 2560383 4915200) 1 49 = true := testOdd_one (or_right_true gap7_19_23_18_wp49_56)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_63_pl : PLift (testOdd (walkStepPred 18 10 0 2560383 4915200) 10 51 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_63 : testOdd (walkStepPred 18 10 0 2560383 4915200) 10 51 = true := gap7_19_23_18_wo_63_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_64_pl : PLift (testOdd (walkStepPred 18 10 0 2560383 4915200) 16 71 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_64 : testOdd (walkStepPred 18 10 0 2560383 4915200) 16 71 = true := gap7_19_23_18_wo_64_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_65_pl : PLift (testOdd (walkStepPred 18 10 0 2560383 4915200) 24 103 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_65 : testOdd (walkStepPred 18 10 0 2560383 4915200) 24 103 = true := gap7_19_23_18_wo_65_pl.down

theorem gap7_19_23_18_wc_66 : testOdd (walkStepPred 18 10 0 2560383 4915200) 6 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_45 gap7_19_23_18_wo_46

theorem gap7_19_23_18_wc_67 : testOdd (walkStepPred 18 10 0 2560383 4915200) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_66 gap7_19_23_18_wo_54

theorem gap7_19_23_18_wc_68 : testOdd (walkStepPred 18 10 0 2560383 4915200) 9 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_67 gap7_19_23_18_wo_55

theorem gap7_19_23_18_wc_69 : testOdd (walkStepPred 18 10 0 2560383 4915200) 19 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_68 gap7_19_23_18_wo_63

theorem gap7_19_23_18_wc_70 : testOdd (walkStepPred 18 10 0 2560383 4915200) 35 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_69 gap7_19_23_18_wo_64

theorem gap7_19_23_18_wc_71 : testOdd (walkStepPred 18 10 0 2560383 4915200) 59 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_70 gap7_19_23_18_wo_65

theorem gap7_19_23_18_wk_44 : walk 18 11 0 (31+2) 2560383 4915200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_71

theorem gap7_19_23_18_wh1_43 : (Nat.ble ((10^21-1)/31+1) 2560383 || walk 18 11 0 (31+2) 2560383 4915200) = true := or_right_true gap7_19_23_18_wk_44

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_72_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 2560383 4915200 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_72 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 2560383 4915200 153600 = true := gap7_19_23_18_wh2_72_pl.down

theorem gap7_19_23_18_wp31_42 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_43 gap7_19_23_18_wh2_72

theorem gap7_19_23_18_wo_41 : testOdd (walkStepPred 18 11 1 82593 153600) 1 31 = true := testOdd_one (or_right_true gap7_19_23_18_wp31_42)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_73_pl : PLift (testOdd (walkStepPred 18 11 1 82593 153600) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_73 : testOdd (walkStepPred 18 11 1 82593 153600) 5 33 = true := gap7_19_23_18_wo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_78_pl : PLift (testOdd (walkStepPred 18 10 0 3551499 6758400) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_78 : testOdd (walkStepPred 18 10 0 3551499 6758400) 2 45 = true := gap7_19_23_18_wo_78_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_79_pl : PLift (testOdd (walkStepPred 18 10 0 3551499 6758400) 6 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_79 : testOdd (walkStepPred 18 10 0 3551499 6758400) 6 49 = true := gap7_19_23_18_wo_79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_80_pl : PLift (testOdd (walkStepPred 18 10 0 3551499 6758400) 33 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_80 : testOdd (walkStepPred 18 10 0 3551499 6758400) 33 61 = true := gap7_19_23_18_wo_80_pl.down

theorem gap7_19_23_18_wc_81 : testOdd (walkStepPred 18 10 0 3551499 6758400) 8 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_78 gap7_19_23_18_wo_79

theorem gap7_19_23_18_wc_82 : testOdd (walkStepPred 18 10 0 3551499 6758400) 41 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_81 gap7_19_23_18_wo_80

theorem gap7_19_23_18_wk_77 : walk 18 11 0 (43+2) 3551499 6758400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_82

theorem gap7_19_23_18_wh1_76 : (Nat.ble ((10^21-1)/43+1) 3551499 || walk 18 11 0 (43+2) 3551499 6758400) = true := or_right_true gap7_19_23_18_wk_77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_83_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 29 3551499 6758400 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_83 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 29 3551499 6758400 153600 = true := gap7_19_23_18_wh2_83_pl.down

theorem gap7_19_23_18_wp43_75 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_76 gap7_19_23_18_wh2_83

theorem gap7_19_23_18_wo_74 : testOdd (walkStepPred 18 11 1 82593 153600) 1 43 = true := testOdd_one (or_right_true gap7_19_23_18_wp43_75)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_84_pl : PLift (testOdd (walkStepPred 18 11 1 82593 153600) 1 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_84 : testOdd (walkStepPred 18 11 1 82593 153600) 1 45 = true := gap7_19_23_18_wo_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh1_87_pl : PLift ((Nat.ble ((10^21-1)/47+1) 3881871 || walk 18 11 0 (47+2) 3881871 7372800) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh1_87 : (Nat.ble ((10^21-1)/47+1) 3881871 || walk 18 11 0 (47+2) 3881871 7372800) = true := gap7_19_23_18_wh1_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_88_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 29 3881871 7372800 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_88 : powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 29 3881871 7372800 153600 = true := gap7_19_23_18_wh2_88_pl.down

theorem gap7_19_23_18_wp47_86 : powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_87 gap7_19_23_18_wh2_88

theorem gap7_19_23_18_wo_85 : testOdd (walkStepPred 18 11 1 82593 153600) 1 47 = true := testOdd_one (or_right_true gap7_19_23_18_wp47_86)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_93_pl : PLift (testOdd (walkStepPred 18 10 0 4047057 7680000) 19 51 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_93 : testOdd (walkStepPred 18 10 0 4047057 7680000) 19 51 = true := gap7_19_23_18_wo_93_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_94_pl : PLift (testOdd (walkStepPred 18 10 0 4047057 7680000) 16 89 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_94 : testOdd (walkStepPred 18 10 0 4047057 7680000) 16 89 = true := gap7_19_23_18_wo_94_pl.down

theorem gap7_19_23_18_wc_95 : testOdd (walkStepPred 18 10 0 4047057 7680000) 35 51 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_93 gap7_19_23_18_wo_94

theorem gap7_19_23_18_wk_92 : walk 18 11 0 (49+2) 4047057 7680000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_95

theorem gap7_19_23_18_wh1_91 : (Nat.ble ((10^21-1)/49+1) 4047057 || walk 18 11 0 (49+2) 4047057 7680000) = true := or_right_true gap7_19_23_18_wk_92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_96_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 18 11 0 (49+2)) 29 4047057 7680000 153600 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_96 : powLoop 49 ((10^21-1)/49+1) (walk 18 11 0 (49+2)) 29 4047057 7680000 153600 = true := gap7_19_23_18_wh2_96_pl.down

theorem gap7_19_23_18_wp49_90 : powLoop 49 ((10^21-1)/49+1) (walk 18 11 0 (49+2)) 30 82593 153600 153600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_91 gap7_19_23_18_wh2_96

theorem gap7_19_23_18_wo_89 : testOdd (walkStepPred 18 11 1 82593 153600) 1 49 = true := testOdd_one (or_right_true gap7_19_23_18_wp49_90)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_97_pl : PLift (testOdd (walkStepPred 18 11 1 82593 153600) 5 51 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_97 : testOdd (walkStepPred 18 11 1 82593 153600) 5 51 = true := gap7_19_23_18_wo_97_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_98_pl : PLift (testOdd (walkStepPred 18 11 1 82593 153600) 6 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_98 : testOdd (walkStepPred 18 11 1 82593 153600) 6 61 = true := gap7_19_23_18_wo_98_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_99_pl : PLift (testOdd (walkStepPred 18 11 1 82593 153600) 16 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_99 : testOdd (walkStepPred 18 11 1 82593 153600) 16 73 = true := gap7_19_23_18_wo_99_pl.down

theorem gap7_19_23_18_wc_100 : testOdd (walkStepPred 18 11 1 82593 153600) 3 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_8 gap7_19_23_18_wo_9

theorem gap7_19_23_18_wc_101 : testOdd (walkStepPred 18 11 1 82593 153600) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_100 gap7_19_23_18_wo_41

theorem gap7_19_23_18_wc_102 : testOdd (walkStepPred 18 11 1 82593 153600) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_101 gap7_19_23_18_wo_73

theorem gap7_19_23_18_wc_103 : testOdd (walkStepPred 18 11 1 82593 153600) 10 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_102 gap7_19_23_18_wo_74

theorem gap7_19_23_18_wc_104 : testOdd (walkStepPred 18 11 1 82593 153600) 11 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_103 gap7_19_23_18_wo_84

theorem gap7_19_23_18_wc_105 : testOdd (walkStepPred 18 11 1 82593 153600) 12 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_104 gap7_19_23_18_wo_85

theorem gap7_19_23_18_wc_106 : testOdd (walkStepPred 18 11 1 82593 153600) 13 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_105 gap7_19_23_18_wo_89

theorem gap7_19_23_18_wc_107 : testOdd (walkStepPred 18 11 1 82593 153600) 18 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_106 gap7_19_23_18_wo_97

theorem gap7_19_23_18_wc_108 : testOdd (walkStepPred 18 11 1 82593 153600) 24 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_107 gap7_19_23_18_wo_98

theorem gap7_19_23_18_wc_109 : testOdd (walkStepPred 18 11 1 82593 153600) 40 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_108 gap7_19_23_18_wo_99

theorem gap7_19_23_18_w12_7 : walk 18 12 1 (case7_19_23.v+2) 82593 153600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_109

theorem gap7_19_23_18_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 82593 || (gapBody3 case7_19_23 18) 82593 153600) = true := or_right_true (or_right_true gap7_19_23_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL2h2_110_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 82593 153600 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL2h2_110 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 82593 153600 6400 = true := gap7_19_23_18_GL2h2_110_pl.down

theorem gap7_19_23_18_GL2_5 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL2h1_6 gap7_19_23_18_GL2h2_110

theorem gap7_19_23_18_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 3591 || (gapV3 case7_19_23 18) 3591 6400) = true := or_right_true gap7_19_23_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_116_pl : PLift (testOdd (walkStepPred 18 11 1 1569267 2926080) 9 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_116 : testOdd (walkStepPred 18 11 1 1569267 2926080) 9 25 = true := gap7_19_23_18_wo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_117_pl : PLift (testOdd (walkStepPred 18 11 1 1569267 2926080) 31 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_117 : testOdd (walkStepPred 18 11 1 1569267 2926080) 31 43 = true := gap7_19_23_18_wo_117_pl.down

theorem gap7_19_23_18_wc_118 : testOdd (walkStepPred 18 11 1 1569267 2926080) 40 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_116 gap7_19_23_18_wo_117

theorem gap7_19_23_18_w12_115 : walk 18 12 1 (case7_19_23.v+2) 1569267 2926080 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_118

theorem gap7_19_23_18_GL2h1_114 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1569267 || (gapBody3 case7_19_23 18) 1569267 2926080) = true := or_right_true (or_right_true gap7_19_23_18_w12_115)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL2h2_119_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 1569267 2926080 121920 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL2h2_119 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 1569267 2926080 121920 = true := gap7_19_23_18_GL2h2_119_pl.down

theorem gap7_19_23_18_GL2_113 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 30 68229 121920 121920 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL2h1_114 gap7_19_23_18_GL2h2_119

theorem gap7_19_23_18_GL1h1_112 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 68229 || (gapV3 case7_19_23 18) 68229 121920) = true := or_right_true gap7_19_23_18_GL2_113

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_125_pl : PLift (testOdd (walkStepPred 18 11 1 29816073 55603200) 11 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_125 : testOdd (walkStepPred 18 11 1 29816073 55603200) 11 25 = true := gap7_19_23_18_wo_125_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_126_pl : PLift (testOdd (walkStepPred 18 11 1 29816073 55603200) 22 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_126 : testOdd (walkStepPred 18 11 1 29816073 55603200) 22 47 = true := gap7_19_23_18_wo_126_pl.down

theorem gap7_19_23_18_wc_127 : testOdd (walkStepPred 18 11 1 29816073 55603200) 33 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_125 gap7_19_23_18_wo_126

theorem gap7_19_23_18_w12_124 : walk 18 12 1 (case7_19_23.v+2) 29816073 55603200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_127

theorem gap7_19_23_18_GL2h1_123 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 29816073 || (gapBody3 case7_19_23 18) 29816073 55603200) = true := or_right_true (or_right_true gap7_19_23_18_w12_124)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL2h2_128_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 29816073 55603200 2316800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL2h2_128 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 29816073 55603200 2316800 = true := gap7_19_23_18_GL2h2_128_pl.down

theorem gap7_19_23_18_GL2_122 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 30 1296351 2316800 2316800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL2h1_123 gap7_19_23_18_GL2h2_128

theorem gap7_19_23_18_GL1h1_121 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1296351 || (gapV3 case7_19_23 18) 1296351 2316800) = true := or_right_true gap7_19_23_18_GL2_122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL1h2_129_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 27 1296351 2316800 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL1h2_129 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 27 1296351 2316800 320 = true := gap7_19_23_18_GL1h2_129_pl.down

theorem gap7_19_23_18_GL1h2_120 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 28 68229 121920 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL1h1_121 gap7_19_23_18_GL1h2_129

theorem gap7_19_23_18_GL1h2_111 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 29 3591 6400 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL1h1_112 gap7_19_23_18_GL1h2_120

theorem gap7_19_23_18_GL1_3 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL1h1_4 gap7_19_23_18_GL1h2_111

theorem gap7_19_23_18_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 189 || (gapQ3 case7_19_23 18) 189 320) = true := or_right_true gap7_19_23_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL0h1_131_pl : PLift ((Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (gapQ3 case7_19_23 18) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL0h1_131 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1323 || (gapQ3 case7_19_23 18) 1323 2280) = true := gap7_19_23_18_GL0h1_131_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_139_pl : PLift (testOdd (walkStepPred 18 11 1 4047057 7680000) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_139 : testOdd (walkStepPred 18 11 1 4047057 7680000) 2 25 = true := gap7_19_23_18_wo_139_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh1_142_pl : PLift ((Nat.ble ((10^21-1)/29+1) 117364653 || walk 18 11 0 (29+2) 117364653 230400000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh1_142 : (Nat.ble ((10^21-1)/29+1) 117364653 || walk 18 11 0 (29+2) 117364653 230400000) = true := gap7_19_23_18_wh1_142_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_143_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 29 117364653 230400000 7680000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_143 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 29 117364653 230400000 7680000 = true := gap7_19_23_18_wh2_143_pl.down

theorem gap7_19_23_18_wp29_141 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 30 4047057 7680000 7680000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_142 gap7_19_23_18_wh2_143

theorem gap7_19_23_18_wo_140 : testOdd (walkStepPred 18 11 1 4047057 7680000) 1 29 = true := testOdd_one (or_right_true gap7_19_23_18_wp29_141)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_148_pl : PLift (testOdd (walkStepPred 18 10 0 125458767 245760000) 27 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_148 : testOdd (walkStepPred 18 10 0 125458767 245760000) 27 49 = true := gap7_19_23_18_wo_148_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_149_pl : PLift (testOdd (walkStepPred 18 10 0 125458767 245760000) 71 103 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_149 : testOdd (walkStepPred 18 10 0 125458767 245760000) 71 103 = true := gap7_19_23_18_wo_149_pl.down

theorem gap7_19_23_18_wc_150 : testOdd (walkStepPred 18 10 0 125458767 245760000) 98 49 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_148 gap7_19_23_18_wo_149

theorem gap7_19_23_18_wk_147 : walk 18 11 0 (31+2) 125458767 245760000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_150

theorem gap7_19_23_18_wh1_146 : (Nat.ble ((10^21-1)/31+1) 125458767 || walk 18 11 0 (31+2) 125458767 245760000) = true := or_right_true gap7_19_23_18_wk_147

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wh2_151_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 125458767 245760000 7680000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wh2_151 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 125458767 245760000 7680000 = true := gap7_19_23_18_wh2_151_pl.down

theorem gap7_19_23_18_wp31_145 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 30 4047057 7680000 7680000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_wh1_146 gap7_19_23_18_wh2_151

theorem gap7_19_23_18_wo_144 : testOdd (walkStepPred 18 11 1 4047057 7680000) 1 31 = true := testOdd_one (or_right_true gap7_19_23_18_wp31_145)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_152_pl : PLift (testOdd (walkStepPred 18 11 1 4047057 7680000) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_152 : testOdd (walkStepPred 18 11 1 4047057 7680000) 7 33 = true := gap7_19_23_18_wo_152_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_153_pl : PLift (testOdd (walkStepPred 18 11 1 4047057 7680000) 6 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_153 : testOdd (walkStepPred 18 11 1 4047057 7680000) 6 47 = true := gap7_19_23_18_wo_153_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_154_pl : PLift (testOdd (walkStepPred 18 11 1 4047057 7680000) 16 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_154 : testOdd (walkStepPred 18 11 1 4047057 7680000) 16 59 = true := gap7_19_23_18_wo_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_155_pl : PLift (testOdd (walkStepPred 18 11 1 4047057 7680000) 15 91 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_155 : testOdd (walkStepPred 18 11 1 4047057 7680000) 15 91 = true := gap7_19_23_18_wo_155_pl.down

theorem gap7_19_23_18_wc_156 : testOdd (walkStepPred 18 11 1 4047057 7680000) 3 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_139 gap7_19_23_18_wo_140

theorem gap7_19_23_18_wc_157 : testOdd (walkStepPred 18 11 1 4047057 7680000) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_156 gap7_19_23_18_wo_144

theorem gap7_19_23_18_wc_158 : testOdd (walkStepPred 18 11 1 4047057 7680000) 11 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_157 gap7_19_23_18_wo_152

theorem gap7_19_23_18_wc_159 : testOdd (walkStepPred 18 11 1 4047057 7680000) 17 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_158 gap7_19_23_18_wo_153

theorem gap7_19_23_18_wc_160 : testOdd (walkStepPred 18 11 1 4047057 7680000) 33 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_159 gap7_19_23_18_wo_154

theorem gap7_19_23_18_wc_161 : testOdd (walkStepPred 18 11 1 4047057 7680000) 48 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wc_160 gap7_19_23_18_wo_155

theorem gap7_19_23_18_w12_138 : walk 18 12 1 (case7_19_23.v+2) 4047057 7680000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_161

theorem gap7_19_23_18_GL2h1_137 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 4047057 || (gapBody3 case7_19_23 18) 4047057 7680000) = true := or_right_true (or_right_true gap7_19_23_18_w12_138)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL2h2_162_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 4047057 7680000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL2h2_162 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 4047057 7680000 320000 = true := gap7_19_23_18_GL2h2_162_pl.down

theorem gap7_19_23_18_GL2_136 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL2h1_137 gap7_19_23_18_GL2h2_162

theorem gap7_19_23_18_GL1h1_135 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 175959 || (gapV3 case7_19_23 18) 175959 320000) = true := or_right_true gap7_19_23_18_GL2_136

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL1h2_163_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL1h2_163 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 29 175959 320000 16000 = true := gap7_19_23_18_GL1h2_163_pl.down

theorem gap7_19_23_18_GL1_134 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL1h1_135 gap7_19_23_18_GL1h2_163

theorem gap7_19_23_18_GL0h1_133 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 9261 || (gapQ3 case7_19_23 18) 9261 16000) = true := or_right_true gap7_19_23_18_GL1_134

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_171_pl : PLift (testOdd (walkStepPred 18 11 1 28329399 53779200) 11 25 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_171 : testOdd (walkStepPred 18 11 1 28329399 53779200) 11 25 = true := gap7_19_23_18_wo_171_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_wo_172_pl : PLift (testOdd (walkStepPred 18 11 1 28329399 53779200) 37 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_wo_172 : testOdd (walkStepPred 18 11 1 28329399 53779200) 37 47 = true := gap7_19_23_18_wo_172_pl.down

theorem gap7_19_23_18_wc_173 : testOdd (walkStepPred 18 11 1 28329399 53779200) 48 25 = true := testOdd_split_eq (by decide) (by decide) gap7_19_23_18_wo_171 gap7_19_23_18_wo_172

theorem gap7_19_23_18_w12_170 : walk 18 12 1 (case7_19_23.v+2) 28329399 53779200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_23_18_wc_173

theorem gap7_19_23_18_GL2h1_169 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 28329399 || (gapBody3 case7_19_23 18) 28329399 53779200) = true := or_right_true (or_right_true gap7_19_23_18_w12_170)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL2h2_174_pl : PLift (powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 28329399 53779200 2240800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL2h2_174 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 29 28329399 53779200 2240800 = true := gap7_19_23_18_GL2h2_174_pl.down

theorem gap7_19_23_18_GL2_168 : powLoop case7_19_23.v ((10^21-1)/case7_19_23.v+1) (gapBody3 case7_19_23 18) 30 1231713 2240800 2240800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL2h1_169 gap7_19_23_18_GL2h2_174

theorem gap7_19_23_18_GL1h1_167 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 1231713 || (gapV3 case7_19_23 18) 1231713 2240800) = true := or_right_true gap7_19_23_18_GL2_168

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL1h2_175_pl : PLift (powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 29 1231713 2240800 112040 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL1h2_175 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 29 1231713 2240800 112040 = true := gap7_19_23_18_GL1h2_175_pl.down

theorem gap7_19_23_18_GL1_166 : powLoop case7_19_23.q ((10^21-1)/case7_19_23.v+1) (gapV3 case7_19_23 18) 30 64827 112040 112040 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL1h1_167 gap7_19_23_18_GL1h2_175

theorem gap7_19_23_18_GL0h1_165 : (Nat.ble ((10^21-1)/case7_19_23.v+1) 64827 || (gapQ3 case7_19_23 18) 64827 112040) = true := or_right_true gap7_19_23_18_GL1_166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_23_18_GL0h2_176_pl : PLift (powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 18) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_23_18_GL0h2_176 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 18) 26 64827 112040 40 = true := gap7_19_23_18_GL0h2_176_pl.down

theorem gap7_19_23_18_GL0h2_164 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 18) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL0h1_165 gap7_19_23_18_GL0h2_176

theorem gap7_19_23_18_GL0h2_132 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 18) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL0h1_133 gap7_19_23_18_GL0h2_164

theorem gap7_19_23_18_GL0h2_130 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 18) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL0h1_131 gap7_19_23_18_GL0h2_132

theorem gap7_19_23_18_gtop_1 : powLoop case7_19_23.p ((10^21-1)/case7_19_23.v+1) (gapQ3 case7_19_23 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_23_18_GL0h1_2 gap7_19_23_18_GL0h2_130

theorem gap7_19_23_18 : scanGap case7_19_23 18 = true := gap7_19_23_18_gtop_1

theorem scan7_19_23 : ScanOK case7_19_23 := ⟨boot7_19_23, fun z hz => by
  simp only [case7_19_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_23_2
  · exact gap7_19_23_5
  · exact gap7_19_23_6
  · exact gap7_19_23_14
  · exact gap7_19_23_15
  · exact gap7_19_23_18
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_29_pl : PLift (Seeded case7_19_29) := ⟨
  start (g:=18) (k:=97) (n:=26681) (last:=29)
    (L:=[1, 3, 7, 9, 19, 21, 27, 29]) (D:=[57, 63, 87, 133, 171, 189, 203, 261, 399, 513, 551, 609, 783, 1197, 1653, 1827, 3591, 3857, 4959, 5481]) (by decide +kernel)⟩
theorem seed7_19_29 : Seeded case7_19_29 := seed7_19_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 104139 192000) 15 31 = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_bo_8 : testOdd (bootStepPred 13365 48 7 104139 192000) 15 31 = true := boot7_19_29_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 104139 192000) 22 61 = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_bo_9 : testOdd (bootStepPred 13365 48 7 104139 192000) 22 61 = true := boot7_19_29_bo_9_pl.down

theorem boot7_19_29_bc_10 : testOdd (bootStepPred 13365 48 7 104139 192000) 37 31 = true := testOdd_split_eq (by decide) (by decide) boot7_19_29_bo_8 boot7_19_29_bo_9

theorem boot7_19_29_b8_7 : bootstrap 13365 48 8 (case7_19_29.v+2) 104139 192000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_19_29_bc_10

theorem boot7_19_29_BL2h1_6 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 104139 || (bootBody3 case7_19_29) 104139 192000) = true := or_right_true boot7_19_29_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_BL2h2_11_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (bootBody3 case7_19_29) 29 104139 192000 6400 = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_BL2h2_11 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (bootBody3 case7_19_29) 29 104139 192000 6400 = true := boot7_19_29_BL2h2_11_pl.down

theorem boot7_19_29_BL2_5 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (bootBody3 case7_19_29) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_29_BL2h1_6 boot7_19_29_BL2h2_11

theorem boot7_19_29_BL1h1_4 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 3591 || (bootV3 case7_19_29) 3591 6400) = true := or_right_true boot7_19_29_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_BL1h2_12_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (bootV3 case7_19_29) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_BL1h2_12 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (bootV3 case7_19_29) 29 3591 6400 320 = true := boot7_19_29_BL1h2_12_pl.down

theorem boot7_19_29_BL1_3 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (bootV3 case7_19_29) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_29_BL1h1_4 boot7_19_29_BL1h2_12

theorem boot7_19_29_BL0h1_2 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (bootQ3 case7_19_29) 189 320) = true := or_right_true boot7_19_29_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_BL1h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_29.v+1) 25137 || (bootV3 case7_19_29) 25137 45600) = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_BL1h1_16 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 25137 || (bootV3 case7_19_29) 25137 45600) = true := boot7_19_29_BL1h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_BL1h2_17_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (bootV3 case7_19_29) 29 25137 45600 2280 = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_BL1h2_17 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (bootV3 case7_19_29) 29 25137 45600 2280 = true := boot7_19_29_BL1h2_17_pl.down

theorem boot7_19_29_BL1_15 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (bootV3 case7_19_29) 30 1323 2280 2280 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_29_BL1h1_16 boot7_19_29_BL1h2_17

theorem boot7_19_29_BL0h1_14 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 1323 || (bootQ3 case7_19_29) 1323 2280) = true := or_right_true boot7_19_29_BL1_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_29_BL0h2_18_pl : PLift (powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (bootQ3 case7_19_29) 28 1323 2280 40 = true) := ⟨by decide +kernel⟩
theorem boot7_19_29_BL0h2_18 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (bootQ3 case7_19_29) 28 1323 2280 40 = true := boot7_19_29_BL0h2_18_pl.down

theorem boot7_19_29_BL0h2_13 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (bootQ3 case7_19_29) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_29_BL0h1_14 boot7_19_29_BL0h2_18

theorem boot7_19_29_btop_1 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (bootQ3 case7_19_29) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_29_BL0h1_2 boot7_19_29_BL0h2_13

theorem boot7_19_29 : scanBoot case7_19_29 = true := boot7_19_29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_2_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (gapQ3 case7_19_29 2) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_2_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (gapQ3 case7_19_29 2) 189 320) = true := gap7_19_29_2_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_2_GL0h2_3_pl : PLift (powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 2) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_2_GL0h2_3 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 2) 29 189 320 40 = true := gap7_19_29_2_GL0h2_3_pl.down

theorem gap7_19_29_2_gtop_1 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 2) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_2_GL0h1_2 gap7_19_29_2_GL0h2_3

theorem gap7_19_29_2 : scanGap case7_19_29 2 = true := gap7_19_29_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_5_pl : PLift (scanGap case7_19_29 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_5 : scanGap case7_19_29 5 = true := gap7_19_29_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_12_pl : PLift (testOdd (walkStepPred 6 10 0 3228309 6144000) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_12 : testOdd (walkStepPred 6 10 0 3228309 6144000) 8 33 = true := gap7_19_29_6_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_13_pl : PLift (testOdd (walkStepPred 6 10 0 3228309 6144000) 39 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_13 : testOdd (walkStepPred 6 10 0 3228309 6144000) 39 49 = true := gap7_19_29_6_wo_13_pl.down

theorem gap7_19_29_6_wc_14 : testOdd (walkStepPred 6 10 0 3228309 6144000) 47 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wo_12 gap7_19_29_6_wo_13

theorem gap7_19_29_6_wk_11 : walk 6 11 0 (31+2) 3228309 6144000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_6_wc_14

theorem gap7_19_29_6_wh1_10 : (Nat.ble ((10^21-1)/31+1) 3228309 || walk 6 11 0 (31+2) 3228309 6144000) = true := or_right_true gap7_19_29_6_wk_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wh2_15_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 29 3228309 6144000 192000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wh2_15 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 29 3228309 6144000 192000 = true := gap7_19_29_6_wh2_15_pl.down

theorem gap7_19_29_6_wp31_9 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 0 (31+2)) 30 104139 192000 192000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_wh1_10 gap7_19_29_6_wh2_15

theorem gap7_19_29_6_wo_8 : testOdd (walkStepPred 6 11 1 104139 192000) 1 31 = true := testOdd_one (or_right_true gap7_19_29_6_wp31_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_16_pl : PLift (testOdd (walkStepPred 6 11 1 104139 192000) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_16 : testOdd (walkStepPred 6 11 1 104139 192000) 5 33 = true := gap7_19_29_6_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_17_pl : PLift (testOdd (walkStepPred 6 11 1 104139 192000) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_17 : testOdd (walkStepPred 6 11 1 104139 192000) 2 43 = true := gap7_19_29_6_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_18_pl : PLift (testOdd (walkStepPred 6 11 1 104139 192000) 7 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_18 : testOdd (walkStepPred 6 11 1 104139 192000) 7 47 = true := gap7_19_29_6_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_19_pl : PLift (testOdd (walkStepPred 6 11 1 104139 192000) 22 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_19 : testOdd (walkStepPred 6 11 1 104139 192000) 22 61 = true := gap7_19_29_6_wo_19_pl.down

theorem gap7_19_29_6_wc_20 : testOdd (walkStepPred 6 11 1 104139 192000) 6 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wo_8 gap7_19_29_6_wo_16

theorem gap7_19_29_6_wc_21 : testOdd (walkStepPred 6 11 1 104139 192000) 8 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wc_20 gap7_19_29_6_wo_17

theorem gap7_19_29_6_wc_22 : testOdd (walkStepPred 6 11 1 104139 192000) 15 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wc_21 gap7_19_29_6_wo_18

theorem gap7_19_29_6_wc_23 : testOdd (walkStepPred 6 11 1 104139 192000) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wc_22 gap7_19_29_6_wo_19

theorem gap7_19_29_6_w12_7 : walk 6 12 1 (case7_19_29.v+2) 104139 192000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_6_wc_23

theorem gap7_19_29_6_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 104139 || (gapBody3 case7_19_29 6) 104139 192000) = true := or_right_true (or_right_true gap7_19_29_6_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_27_pl : PLift (testOdd (walkStepPred 6 11 1 3020031 5574400) 9 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_27 : testOdd (walkStepPred 6 11 1 3020031 5574400) 9 31 = true := gap7_19_29_6_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_28_pl : PLift (testOdd (walkStepPred 6 11 1 3020031 5574400) 21 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_28 : testOdd (walkStepPred 6 11 1 3020031 5574400) 21 49 = true := gap7_19_29_6_wo_28_pl.down

theorem gap7_19_29_6_wc_29 : testOdd (walkStepPred 6 11 1 3020031 5574400) 30 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wo_27 gap7_19_29_6_wo_28

theorem gap7_19_29_6_w12_26 : walk 6 12 1 (case7_19_29.v+2) 3020031 5574400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_6_wc_29

theorem gap7_19_29_6_GL2h1_25 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 3020031 || (gapBody3 case7_19_29 6) 3020031 5574400) = true := or_right_true (or_right_true gap7_19_29_6_w12_26)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_GL2h2_30_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 28 3020031 5574400 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_GL2h2_30 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 28 3020031 5574400 6400 = true := gap7_19_29_6_GL2h2_30_pl.down

theorem gap7_19_29_6_GL2h2_24 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 29 104139 192000 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL2h1_25 gap7_19_29_6_GL2h2_30

theorem gap7_19_29_6_GL2_5 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL2h1_6 gap7_19_29_6_GL2h2_24

theorem gap7_19_29_6_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 3591 || (gapV3 case7_19_29 6) 3591 6400) = true := or_right_true gap7_19_29_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_GL1h2_31_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 6) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_GL1h2_31 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 6) 29 3591 6400 320 = true := gap7_19_29_6_GL1h2_31_pl.down

theorem gap7_19_29_6_GL1_3 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL1h1_4 gap7_19_29_6_GL1h2_31

theorem gap7_19_29_6_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (gapQ3 case7_19_29 6) 189 320) = true := or_right_true gap7_19_29_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_GL0h1_33_pl : PLift ((Nat.ble ((10^21-1)/case7_19_29.v+1) 1323 || (gapQ3 case7_19_29 6) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_GL0h1_33 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 1323 || (gapQ3 case7_19_29 6) 1323 2280) = true := gap7_19_29_6_GL0h1_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_41_pl : PLift (testOdd (walkStepPred 6 11 1 5102811 9600000) 9 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_41 : testOdd (walkStepPred 6 11 1 5102811 9600000) 9 31 = true := gap7_19_29_6_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_wo_42_pl : PLift (testOdd (walkStepPred 6 11 1 5102811 9600000) 35 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_wo_42 : testOdd (walkStepPred 6 11 1 5102811 9600000) 35 49 = true := gap7_19_29_6_wo_42_pl.down

theorem gap7_19_29_6_wc_43 : testOdd (walkStepPred 6 11 1 5102811 9600000) 44 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_6_wo_41 gap7_19_29_6_wo_42

theorem gap7_19_29_6_w12_40 : walk 6 12 1 (case7_19_29.v+2) 5102811 9600000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_6_wc_43

theorem gap7_19_29_6_GL2h1_39 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 5102811 || (gapBody3 case7_19_29 6) 5102811 9600000) = true := or_right_true (or_right_true gap7_19_29_6_w12_40)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_GL2h2_44_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 29 5102811 9600000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_GL2h2_44 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 29 5102811 9600000 320000 = true := gap7_19_29_6_GL2h2_44_pl.down

theorem gap7_19_29_6_GL2_38 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 6) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL2h1_39 gap7_19_29_6_GL2h2_44

theorem gap7_19_29_6_GL1h1_37 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 175959 || (gapV3 case7_19_29 6) 175959 320000) = true := or_right_true gap7_19_29_6_GL2_38

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_GL1h2_45_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 6) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_GL1h2_45 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 6) 29 175959 320000 16000 = true := gap7_19_29_6_GL1h2_45_pl.down

theorem gap7_19_29_6_GL1_36 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 6) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL1h1_37 gap7_19_29_6_GL1h2_45

theorem gap7_19_29_6_GL0h1_35 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 9261 || (gapQ3 case7_19_29 6) 9261 16000) = true := or_right_true gap7_19_29_6_GL1_36

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_6_GL0h2_46_pl : PLift (powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 6) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_6_GL0h2_46 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 6) 27 9261 16000 40 = true := gap7_19_29_6_GL0h2_46_pl.down

theorem gap7_19_29_6_GL0h2_34 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 6) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL0h1_35 gap7_19_29_6_GL0h2_46

theorem gap7_19_29_6_GL0h2_32 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 6) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL0h1_33 gap7_19_29_6_GL0h2_34

theorem gap7_19_29_6_gtop_1 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_6_GL0h1_2 gap7_19_29_6_GL0h2_32

theorem gap7_19_29_6 : scanGap case7_19_29 6 = true := gap7_19_29_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_14_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (gapQ3 case7_19_29 14) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_14_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (gapQ3 case7_19_29 14) 189 320) = true := gap7_19_29_14_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_14_GL0h2_3_pl : PLift (powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 14) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_14_GL0h2_3 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 14) 29 189 320 40 = true := gap7_19_29_14_GL0h2_3_pl.down

theorem gap7_19_29_14_gtop_1 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 14) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_14_GL0h1_2 gap7_19_29_14_GL0h2_3

theorem gap7_19_29_14 : scanGap case7_19_29 14 = true := gap7_19_29_14_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_15_pl : PLift (scanGap case7_19_29 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_15 : scanGap case7_19_29 15 = true := gap7_19_29_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_12_pl : PLift (testOdd (walkStepPred 18 10 0 3228309 6144000) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_12 : testOdd (walkStepPred 18 10 0 3228309 6144000) 7 33 = true := gap7_19_29_18_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_13_pl : PLift (testOdd (walkStepPred 18 10 0 3228309 6144000) 1 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_13 : testOdd (walkStepPred 18 10 0 3228309 6144000) 1 47 = true := gap7_19_29_18_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_14_pl : PLift (testOdd (walkStepPred 18 10 0 3228309 6144000) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_14 : testOdd (walkStepPred 18 10 0 3228309 6144000) 9 49 = true := gap7_19_29_18_wo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_15_pl : PLift (testOdd (walkStepPred 18 10 0 3228309 6144000) 30 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_15 : testOdd (walkStepPred 18 10 0 3228309 6144000) 30 67 = true := gap7_19_29_18_wo_15_pl.down

theorem gap7_19_29_18_wc_16 : testOdd (walkStepPred 18 10 0 3228309 6144000) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wo_12 gap7_19_29_18_wo_13

theorem gap7_19_29_18_wc_17 : testOdd (walkStepPred 18 10 0 3228309 6144000) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_16 gap7_19_29_18_wo_14

theorem gap7_19_29_18_wc_18 : testOdd (walkStepPred 18 10 0 3228309 6144000) 47 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_17 gap7_19_29_18_wo_15

theorem gap7_19_29_18_wk_11 : walk 18 11 0 (31+2) 3228309 6144000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_18_wc_18

theorem gap7_19_29_18_wh1_10 : (Nat.ble ((10^21-1)/31+1) 3228309 || walk 18 11 0 (31+2) 3228309 6144000) = true := or_right_true gap7_19_29_18_wk_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wh2_19_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 3228309 6144000 192000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wh2_19 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 3228309 6144000 192000 = true := gap7_19_29_18_wh2_19_pl.down

theorem gap7_19_29_18_wp31_9 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 30 104139 192000 192000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_wh1_10 gap7_19_29_18_wh2_19

theorem gap7_19_29_18_wo_8 : testOdd (walkStepPred 18 11 1 104139 192000) 1 31 = true := testOdd_one (or_right_true gap7_19_29_18_wp31_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_20_pl : PLift (testOdd (walkStepPred 18 11 1 104139 192000) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_20 : testOdd (walkStepPred 18 11 1 104139 192000) 5 33 = true := gap7_19_29_18_wo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_25_pl : PLift (testOdd (walkStepPred 18 10 0 4477977 8448000) 8 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_25 : testOdd (walkStepPred 18 10 0 4477977 8448000) 8 45 = true := gap7_19_29_18_wo_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_26_pl : PLift (testOdd (walkStepPred 18 10 0 4477977 8448000) 33 61 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_26 : testOdd (walkStepPred 18 10 0 4477977 8448000) 33 61 = true := gap7_19_29_18_wo_26_pl.down

theorem gap7_19_29_18_wc_27 : testOdd (walkStepPred 18 10 0 4477977 8448000) 41 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wo_25 gap7_19_29_18_wo_26

theorem gap7_19_29_18_wk_24 : walk 18 11 0 (43+2) 4477977 8448000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_18_wc_27

theorem gap7_19_29_18_wh1_23 : (Nat.ble ((10^21-1)/43+1) 4477977 || walk 18 11 0 (43+2) 4477977 8448000) = true := or_right_true gap7_19_29_18_wk_24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wh2_28_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 29 4477977 8448000 192000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wh2_28 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 29 4477977 8448000 192000 = true := gap7_19_29_18_wh2_28_pl.down

theorem gap7_19_29_18_wp43_22 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 30 104139 192000 192000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_wh1_23 gap7_19_29_18_wh2_28

theorem gap7_19_29_18_wo_21 : testOdd (walkStepPred 18 11 1 104139 192000) 1 43 = true := testOdd_one (or_right_true gap7_19_29_18_wp43_22)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_29_pl : PLift (testOdd (walkStepPred 18 11 1 104139 192000) 1 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_29 : testOdd (walkStepPred 18 11 1 104139 192000) 1 45 = true := gap7_19_29_18_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wh1_32_pl : PLift ((Nat.ble ((10^21-1)/47+1) 4894533 || walk 18 11 0 (47+2) 4894533 9216000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wh1_32 : (Nat.ble ((10^21-1)/47+1) 4894533 || walk 18 11 0 (47+2) 4894533 9216000) = true := gap7_19_29_18_wh1_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wh2_33_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 29 4894533 9216000 192000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wh2_33 : powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 29 4894533 9216000 192000 = true := gap7_19_29_18_wh2_33_pl.down

theorem gap7_19_29_18_wp47_31 : powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 30 104139 192000 192000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_wh1_32 gap7_19_29_18_wh2_33

theorem gap7_19_29_18_wo_30 : testOdd (walkStepPred 18 11 1 104139 192000) 1 47 = true := testOdd_one (or_right_true gap7_19_29_18_wp47_31)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_34_pl : PLift (testOdd (walkStepPred 18 11 1 104139 192000) 5 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_34 : testOdd (walkStepPred 18 11 1 104139 192000) 5 49 = true := gap7_19_29_18_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_35_pl : PLift (testOdd (walkStepPred 18 11 1 104139 192000) 4 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_35 : testOdd (walkStepPred 18 11 1 104139 192000) 4 59 = true := gap7_19_29_18_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_36_pl : PLift (testOdd (walkStepPred 18 11 1 104139 192000) 19 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_36 : testOdd (walkStepPred 18 11 1 104139 192000) 19 67 = true := gap7_19_29_18_wo_36_pl.down

theorem gap7_19_29_18_wc_37 : testOdd (walkStepPred 18 11 1 104139 192000) 6 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wo_8 gap7_19_29_18_wo_20

theorem gap7_19_29_18_wc_38 : testOdd (walkStepPred 18 11 1 104139 192000) 7 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_37 gap7_19_29_18_wo_21

theorem gap7_19_29_18_wc_39 : testOdd (walkStepPred 18 11 1 104139 192000) 8 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_38 gap7_19_29_18_wo_29

theorem gap7_19_29_18_wc_40 : testOdd (walkStepPred 18 11 1 104139 192000) 9 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_39 gap7_19_29_18_wo_30

theorem gap7_19_29_18_wc_41 : testOdd (walkStepPred 18 11 1 104139 192000) 14 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_40 gap7_19_29_18_wo_34

theorem gap7_19_29_18_wc_42 : testOdd (walkStepPred 18 11 1 104139 192000) 18 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_41 gap7_19_29_18_wo_35

theorem gap7_19_29_18_wc_43 : testOdd (walkStepPred 18 11 1 104139 192000) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_42 gap7_19_29_18_wo_36

theorem gap7_19_29_18_w12_7 : walk 18 12 1 (case7_19_29.v+2) 104139 192000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_18_wc_43

theorem gap7_19_29_18_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 104139 || (gapBody3 case7_19_29 18) 104139 192000) = true := or_right_true (or_right_true gap7_19_29_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_47_pl : PLift (testOdd (walkStepPred 18 11 1 3020031 5574400) 8 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_47 : testOdd (walkStepPred 18 11 1 3020031 5574400) 8 31 = true := gap7_19_29_18_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_48_pl : PLift (testOdd (walkStepPred 18 11 1 3020031 5574400) 22 47 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_48 : testOdd (walkStepPred 18 11 1 3020031 5574400) 22 47 = true := gap7_19_29_18_wo_48_pl.down

theorem gap7_19_29_18_wc_49 : testOdd (walkStepPred 18 11 1 3020031 5574400) 30 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wo_47 gap7_19_29_18_wo_48

theorem gap7_19_29_18_w12_46 : walk 18 12 1 (case7_19_29.v+2) 3020031 5574400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_18_wc_49

theorem gap7_19_29_18_GL2h1_45 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 3020031 || (gapBody3 case7_19_29 18) 3020031 5574400) = true := or_right_true (or_right_true gap7_19_29_18_w12_46)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL2h2_50_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 28 3020031 5574400 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL2h2_50 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 28 3020031 5574400 6400 = true := gap7_19_29_18_GL2h2_50_pl.down

theorem gap7_19_29_18_GL2h2_44 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 104139 192000 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL2h1_45 gap7_19_29_18_GL2h2_50

theorem gap7_19_29_18_GL2_5 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL2h1_6 gap7_19_29_18_GL2h2_44

theorem gap7_19_29_18_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 3591 || (gapV3 case7_19_29 18) 3591 6400) = true := or_right_true gap7_19_29_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_56_pl : PLift (testOdd (walkStepPred 18 11 1 1978641 3657600) 21 31 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_56 : testOdd (walkStepPred 18 11 1 1978641 3657600) 21 31 = true := gap7_19_29_18_wo_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_57_pl : PLift (testOdd (walkStepPred 18 11 1 1978641 3657600) 13 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_57 : testOdd (walkStepPred 18 11 1 1978641 3657600) 13 73 = true := gap7_19_29_18_wo_57_pl.down

theorem gap7_19_29_18_wc_58 : testOdd (walkStepPred 18 11 1 1978641 3657600) 34 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wo_56 gap7_19_29_18_wo_57

theorem gap7_19_29_18_w12_55 : walk 18 12 1 (case7_19_29.v+2) 1978641 3657600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_18_wc_58

theorem gap7_19_29_18_GL2h1_54 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 1978641 || (gapBody3 case7_19_29 18) 1978641 3657600) = true := or_right_true (or_right_true gap7_19_29_18_w12_55)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL2h2_59_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 1978641 3657600 121920 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL2h2_59 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 1978641 3657600 121920 = true := gap7_19_29_18_GL2h2_59_pl.down

theorem gap7_19_29_18_GL2_53 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 30 68229 121920 121920 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL2h1_54 gap7_19_29_18_GL2h2_59

theorem gap7_19_29_18_GL1h1_52 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 68229 || (gapV3 case7_19_29 18) 68229 121920) = true := or_right_true gap7_19_29_18_GL2_53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL1h2_60_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 28 68229 121920 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL1h2_60 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 28 68229 121920 320 = true := gap7_19_29_18_GL1h2_60_pl.down

theorem gap7_19_29_18_GL1h2_51 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 29 3591 6400 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL1h1_52 gap7_19_29_18_GL1h2_60

theorem gap7_19_29_18_GL1_3 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL1h1_4 gap7_19_29_18_GL1h2_51

theorem gap7_19_29_18_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 189 || (gapQ3 case7_19_29 18) 189 320) = true := or_right_true gap7_19_29_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL0h1_62_pl : PLift ((Nat.ble ((10^21-1)/case7_19_29.v+1) 1323 || (gapQ3 case7_19_29 18) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL0h1_62 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 1323 || (gapQ3 case7_19_29 18) 1323 2280) = true := gap7_19_29_18_GL0h1_62_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wh1_72_pl : PLift ((Nat.ble ((10^21-1)/31+1) 158187141 || walk 18 11 0 (31+2) 158187141 307200000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wh1_72 : (Nat.ble ((10^21-1)/31+1) 158187141 || walk 18 11 0 (31+2) 158187141 307200000) = true := gap7_19_29_18_wh1_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wh2_73_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 158187141 307200000 9600000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wh2_73 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 158187141 307200000 9600000 = true := gap7_19_29_18_wh2_73_pl.down

theorem gap7_19_29_18_wp31_71 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 30 5102811 9600000 9600000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_wh1_72 gap7_19_29_18_wh2_73

theorem gap7_19_29_18_wo_70 : testOdd (walkStepPred 18 11 1 5102811 9600000) 1 31 = true := testOdd_one (or_right_true gap7_19_29_18_wp31_71)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_74_pl : PLift (testOdd (walkStepPred 18 11 1 5102811 9600000) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_74 : testOdd (walkStepPred 18 11 1 5102811 9600000) 8 33 = true := gap7_19_29_18_wo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_75_pl : PLift (testOdd (walkStepPred 18 11 1 5102811 9600000) 12 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_75 : testOdd (walkStepPred 18 11 1 5102811 9600000) 12 49 = true := gap7_19_29_18_wo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_wo_76_pl : PLift (testOdd (walkStepPred 18 11 1 5102811 9600000) 23 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_wo_76 : testOdd (walkStepPred 18 11 1 5102811 9600000) 23 73 = true := gap7_19_29_18_wo_76_pl.down

theorem gap7_19_29_18_wc_77 : testOdd (walkStepPred 18 11 1 5102811 9600000) 9 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wo_70 gap7_19_29_18_wo_74

theorem gap7_19_29_18_wc_78 : testOdd (walkStepPred 18 11 1 5102811 9600000) 21 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_77 gap7_19_29_18_wo_75

theorem gap7_19_29_18_wc_79 : testOdd (walkStepPred 18 11 1 5102811 9600000) 44 31 = true := testOdd_split_eq (by decide) (by decide) gap7_19_29_18_wc_78 gap7_19_29_18_wo_76

theorem gap7_19_29_18_w12_69 : walk 18 12 1 (case7_19_29.v+2) 5102811 9600000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_29_18_wc_79

theorem gap7_19_29_18_GL2h1_68 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 5102811 || (gapBody3 case7_19_29 18) 5102811 9600000) = true := or_right_true (or_right_true gap7_19_29_18_w12_69)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL2h2_80_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 5102811 9600000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL2h2_80 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 5102811 9600000 320000 = true := gap7_19_29_18_GL2h2_80_pl.down

theorem gap7_19_29_18_GL2_67 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL2h1_68 gap7_19_29_18_GL2h2_80

theorem gap7_19_29_18_GL1h1_66 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 175959 || (gapV3 case7_19_29 18) 175959 320000) = true := or_right_true gap7_19_29_18_GL2_67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL1h2_81_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL1h2_81 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 29 175959 320000 16000 = true := gap7_19_29_18_GL1h2_81_pl.down

theorem gap7_19_29_18_GL1_65 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL1h1_66 gap7_19_29_18_GL1h2_81

theorem gap7_19_29_18_GL0h1_64 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 9261 || (gapQ3 case7_19_29 18) 9261 16000) = true := or_right_true gap7_19_29_18_GL1_65

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL2h1_87_pl : PLift ((Nat.ble ((10^21-1)/case7_19_29.v+1) 35719677 || (gapBody3 case7_19_29 18) 35719677 67224000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL2h1_87 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 35719677 || (gapBody3 case7_19_29 18) 35719677 67224000) = true := gap7_19_29_18_GL2h1_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL2h2_88_pl : PLift (powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 35719677 67224000 2240800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL2h2_88 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 29 35719677 67224000 2240800 = true := gap7_19_29_18_GL2h2_88_pl.down

theorem gap7_19_29_18_GL2_86 : powLoop case7_19_29.v ((10^21-1)/case7_19_29.v+1) (gapBody3 case7_19_29 18) 30 1231713 2240800 2240800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL2h1_87 gap7_19_29_18_GL2h2_88

theorem gap7_19_29_18_GL1h1_85 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 1231713 || (gapV3 case7_19_29 18) 1231713 2240800) = true := or_right_true gap7_19_29_18_GL2_86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL1h2_89_pl : PLift (powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 29 1231713 2240800 112040 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL1h2_89 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 29 1231713 2240800 112040 = true := gap7_19_29_18_GL1h2_89_pl.down

theorem gap7_19_29_18_GL1_84 : powLoop case7_19_29.q ((10^21-1)/case7_19_29.v+1) (gapV3 case7_19_29 18) 30 64827 112040 112040 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL1h1_85 gap7_19_29_18_GL1h2_89

theorem gap7_19_29_18_GL0h1_83 : (Nat.ble ((10^21-1)/case7_19_29.v+1) 64827 || (gapQ3 case7_19_29 18) 64827 112040) = true := or_right_true gap7_19_29_18_GL1_84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_29_18_GL0h2_90_pl : PLift (powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 18) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_29_18_GL0h2_90 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 18) 26 64827 112040 40 = true := gap7_19_29_18_GL0h2_90_pl.down

theorem gap7_19_29_18_GL0h2_82 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 18) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL0h1_83 gap7_19_29_18_GL0h2_90

theorem gap7_19_29_18_GL0h2_63 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 18) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL0h1_64 gap7_19_29_18_GL0h2_82

theorem gap7_19_29_18_GL0h2_61 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 18) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL0h1_62 gap7_19_29_18_GL0h2_63

theorem gap7_19_29_18_gtop_1 : powLoop case7_19_29.p ((10^21-1)/case7_19_29.v+1) (gapQ3 case7_19_29 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_29_18_GL0h1_2 gap7_19_29_18_GL0h2_61

theorem gap7_19_29_18 : scanGap case7_19_29 18 = true := gap7_19_29_18_gtop_1

theorem scan7_19_29 : ScanOK case7_19_29 := ⟨boot7_19_29, fun z hz => by
  simp only [case7_19_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_29_2
  · exact gap7_19_29_5
  · exact gap7_19_29_6
  · exact gap7_19_29_14
  · exact gap7_19_29_15
  · exact gap7_19_29_18
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_31_pl : PLift (Seeded case7_19_31) := ⟨
  start (g:=45) (k:=129) (n:=28054) (last:=57)
    (L:=[1, 3, 7, 9, 19, 21, 27, 31, 57]) (D:=[63, 93, 133, 171, 189, 217, 279, 399, 513, 589, 651, 837, 1197, 1767, 1953, 3591, 4123, 5301, 5859]) (by decide +kernel)⟩
theorem seed7_19_31 : Seeded case7_19_31 := seed7_19_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_31_BL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 111321 || (bootBody3 case7_19_31) 111321 204800) = true) := ⟨by decide +kernel⟩
theorem boot7_19_31_BL2h1_6 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 111321 || (bootBody3 case7_19_31) 111321 204800) = true := boot7_19_31_BL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_31_BL2h2_7_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (bootBody3 case7_19_31) 29 111321 204800 6400 = true) := ⟨by decide +kernel⟩
theorem boot7_19_31_BL2h2_7 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (bootBody3 case7_19_31) 29 111321 204800 6400 = true := boot7_19_31_BL2h2_7_pl.down

theorem boot7_19_31_BL2_5 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (bootBody3 case7_19_31) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_31_BL2h1_6 boot7_19_31_BL2h2_7

theorem boot7_19_31_BL1h1_4 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 3591 || (bootV3 case7_19_31) 3591 6400) = true := or_right_true boot7_19_31_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_31_BL1h2_8_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (bootV3 case7_19_31) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem boot7_19_31_BL1h2_8 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (bootV3 case7_19_31) 29 3591 6400 320 = true := boot7_19_31_BL1h2_8_pl.down

theorem boot7_19_31_BL1_3 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (bootV3 case7_19_31) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_31_BL1h1_4 boot7_19_31_BL1h2_8

theorem boot7_19_31_BL0h1_2 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 189 || (bootQ3 case7_19_31) 189 320) = true := or_right_true boot7_19_31_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_31_BL0h1_10_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (bootQ3 case7_19_31) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem boot7_19_31_BL0h1_10 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (bootQ3 case7_19_31) 1323 2280) = true := boot7_19_31_BL0h1_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_31_BL0h2_11_pl : PLift (powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (bootQ3 case7_19_31) 28 1323 2280 40 = true) := ⟨by decide +kernel⟩
theorem boot7_19_31_BL0h2_11 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (bootQ3 case7_19_31) 28 1323 2280 40 = true := boot7_19_31_BL0h2_11_pl.down

theorem boot7_19_31_BL0h2_9 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (bootQ3 case7_19_31) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_31_BL0h1_10 boot7_19_31_BL0h2_11

theorem boot7_19_31_btop_1 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (bootQ3 case7_19_31) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_31_BL0h1_2 boot7_19_31_BL0h2_9

theorem boot7_19_31 : scanBoot case7_19_31 = true := boot7_19_31_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_wo_8_pl : PLift (testOdd (walkStepPred 2 11 1 111321 204800) 17 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_wo_8 : testOdd (walkStepPred 2 11 1 111321 204800) 17 33 = true := gap7_19_31_2_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_wo_9_pl : PLift (testOdd (walkStepPred 2 11 1 111321 204800) 19 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_wo_9 : testOdd (walkStepPred 2 11 1 111321 204800) 19 67 = true := gap7_19_31_2_wo_9_pl.down

theorem gap7_19_31_2_wc_10 : testOdd (walkStepPred 2 11 1 111321 204800) 36 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_2_wo_8 gap7_19_31_2_wo_9

theorem gap7_19_31_2_w12_7 : walk 2 12 1 (case7_19_31.v+2) 111321 204800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_2_wc_10

theorem gap7_19_31_2_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 111321 || (gapBody3 case7_19_31 2) 111321 204800) = true := or_right_true (or_right_true gap7_19_31_2_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_GL2h2_11_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 2) 29 111321 204800 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_GL2h2_11 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 2) 29 111321 204800 6400 = true := gap7_19_31_2_GL2h2_11_pl.down

theorem gap7_19_31_2_GL2_5 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 2) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_2_GL2h1_6 gap7_19_31_2_GL2h2_11

theorem gap7_19_31_2_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 3591 || (gapV3 case7_19_31 2) 3591 6400) = true := or_right_true gap7_19_31_2_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_GL1h2_12_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 2) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_GL1h2_12 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 2) 29 3591 6400 320 = true := gap7_19_31_2_GL1h2_12_pl.down

theorem gap7_19_31_2_GL1_3 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 2) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_2_GL1h1_4 gap7_19_31_2_GL1h2_12

theorem gap7_19_31_2_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 189 || (gapQ3 case7_19_31 2) 189 320) = true := or_right_true gap7_19_31_2_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_GL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 2) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_GL0h1_14 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 2) 1323 2280) = true := gap7_19_31_2_GL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 9261 || (gapQ3 case7_19_31 2) 9261 16000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 9261 || (gapQ3 case7_19_31 2) 9261 16000) = true := gap7_19_31_2_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_2_GL0h2_17_pl : PLift (powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 2) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_2_GL0h2_17 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 2) 27 9261 16000 40 = true := gap7_19_31_2_GL0h2_17_pl.down

theorem gap7_19_31_2_GL0h2_15 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 2) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_2_GL0h1_16 gap7_19_31_2_GL0h2_17

theorem gap7_19_31_2_GL0h2_13 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 2) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_2_GL0h1_14 gap7_19_31_2_GL0h2_15

theorem gap7_19_31_2_gtop_1 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 2) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_2_GL0h1_2 gap7_19_31_2_GL0h2_13

theorem gap7_19_31_2 : scanGap case7_19_31 2 = true := gap7_19_31_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_5_pl : PLift (scanGap case7_19_31 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_5 : scanGap case7_19_31 5 = true := gap7_19_31_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_8_pl : PLift (testOdd (walkStepPred 6 11 1 111321 204800) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_8 : testOdd (walkStepPred 6 11 1 111321 204800) 5 33 = true := gap7_19_31_6_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_13_pl : PLift (testOdd (walkStepPred 6 10 0 4786803 9011200) 28 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_13 : testOdd (walkStepPred 6 10 0 4786803 9011200) 28 45 = true := gap7_19_31_6_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_14_pl : PLift (testOdd (walkStepPred 6 10 0 4786803 9011200) 13 101 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_14 : testOdd (walkStepPred 6 10 0 4786803 9011200) 13 101 = true := gap7_19_31_6_wo_14_pl.down

theorem gap7_19_31_6_wc_15 : testOdd (walkStepPred 6 10 0 4786803 9011200) 41 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_6_wo_13 gap7_19_31_6_wo_14

theorem gap7_19_31_6_wk_12 : walk 6 11 0 (43+2) 4786803 9011200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_6_wc_15

theorem gap7_19_31_6_wh1_11 : (Nat.ble ((10^21-1)/43+1) 4786803 || walk 6 11 0 (43+2) 4786803 9011200) = true := or_right_true gap7_19_31_6_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wh2_16_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 6 11 0 (43+2)) 29 4786803 9011200 204800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wh2_16 : powLoop 43 ((10^21-1)/43+1) (walk 6 11 0 (43+2)) 29 4786803 9011200 204800 = true := gap7_19_31_6_wh2_16_pl.down

theorem gap7_19_31_6_wp43_10 : powLoop 43 ((10^21-1)/43+1) (walk 6 11 0 (43+2)) 30 111321 204800 204800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_wh1_11 gap7_19_31_6_wh2_16

theorem gap7_19_31_6_wo_9 : testOdd (walkStepPred 6 11 1 111321 204800) 1 43 = true := testOdd_one (or_right_true gap7_19_31_6_wp43_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_17_pl : PLift (testOdd (walkStepPred 6 11 1 111321 204800) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_17 : testOdd (walkStepPred 6 11 1 111321 204800) 2 45 = true := gap7_19_31_6_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_18_pl : PLift (testOdd (walkStepPred 6 11 1 111321 204800) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_18 : testOdd (walkStepPred 6 11 1 111321 204800) 9 49 = true := gap7_19_31_6_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_19_pl : PLift (testOdd (walkStepPred 6 11 1 111321 204800) 19 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_19 : testOdd (walkStepPred 6 11 1 111321 204800) 19 67 = true := gap7_19_31_6_wo_19_pl.down

theorem gap7_19_31_6_wc_20 : testOdd (walkStepPred 6 11 1 111321 204800) 6 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_6_wo_8 gap7_19_31_6_wo_9

theorem gap7_19_31_6_wc_21 : testOdd (walkStepPred 6 11 1 111321 204800) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_6_wc_20 gap7_19_31_6_wo_17

theorem gap7_19_31_6_wc_22 : testOdd (walkStepPred 6 11 1 111321 204800) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_6_wc_21 gap7_19_31_6_wo_18

theorem gap7_19_31_6_wc_23 : testOdd (walkStepPred 6 11 1 111321 204800) 36 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_6_wc_22 gap7_19_31_6_wo_19

theorem gap7_19_31_6_w12_7 : walk 6 12 1 (case7_19_31.v+2) 111321 204800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_6_wc_23

theorem gap7_19_31_6_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 111321 || (gapBody3 case7_19_31 6) 111321 204800) = true := or_right_true (or_right_true gap7_19_31_6_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_GL2h2_24_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 6) 29 111321 204800 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_GL2h2_24 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 6) 29 111321 204800 6400 = true := gap7_19_31_6_GL2h2_24_pl.down

theorem gap7_19_31_6_GL2_5 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 6) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL2h1_6 gap7_19_31_6_GL2h2_24

theorem gap7_19_31_6_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 3591 || (gapV3 case7_19_31 6) 3591 6400) = true := or_right_true gap7_19_31_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_GL1h2_25_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 6) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_GL1h2_25 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 6) 29 3591 6400 320 = true := gap7_19_31_6_GL1h2_25_pl.down

theorem gap7_19_31_6_GL1_3 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL1h1_4 gap7_19_31_6_GL1h2_25

theorem gap7_19_31_6_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 189 || (gapQ3 case7_19_31 6) 189 320) = true := or_right_true gap7_19_31_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_GL0h1_27_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 6) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_GL0h1_27 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 6) 1323 2280) = true := gap7_19_31_6_GL0h1_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_35_pl : PLift (testOdd (walkStepPred 6 11 1 5454729 10240000) 13 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_35 : testOdd (walkStepPred 6 11 1 5454729 10240000) 13 33 = true := gap7_19_31_6_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_wo_36_pl : PLift (testOdd (walkStepPred 6 11 1 5454729 10240000) 30 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_wo_36 : testOdd (walkStepPred 6 11 1 5454729 10240000) 30 59 = true := gap7_19_31_6_wo_36_pl.down

theorem gap7_19_31_6_wc_37 : testOdd (walkStepPred 6 11 1 5454729 10240000) 43 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_6_wo_35 gap7_19_31_6_wo_36

theorem gap7_19_31_6_w12_34 : walk 6 12 1 (case7_19_31.v+2) 5454729 10240000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_6_wc_37

theorem gap7_19_31_6_GL2h1_33 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 5454729 || (gapBody3 case7_19_31 6) 5454729 10240000) = true := or_right_true (or_right_true gap7_19_31_6_w12_34)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_GL2h2_38_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 6) 29 5454729 10240000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_GL2h2_38 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 6) 29 5454729 10240000 320000 = true := gap7_19_31_6_GL2h2_38_pl.down

theorem gap7_19_31_6_GL2_32 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 6) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL2h1_33 gap7_19_31_6_GL2h2_38

theorem gap7_19_31_6_GL1h1_31 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 175959 || (gapV3 case7_19_31 6) 175959 320000) = true := or_right_true gap7_19_31_6_GL2_32

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_GL1h2_39_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 6) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_GL1h2_39 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 6) 29 175959 320000 16000 = true := gap7_19_31_6_GL1h2_39_pl.down

theorem gap7_19_31_6_GL1_30 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 6) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL1h1_31 gap7_19_31_6_GL1h2_39

theorem gap7_19_31_6_GL0h1_29 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 9261 || (gapQ3 case7_19_31 6) 9261 16000) = true := or_right_true gap7_19_31_6_GL1_30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_6_GL0h2_40_pl : PLift (powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 6) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_6_GL0h2_40 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 6) 27 9261 16000 40 = true := gap7_19_31_6_GL0h2_40_pl.down

theorem gap7_19_31_6_GL0h2_28 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 6) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL0h1_29 gap7_19_31_6_GL0h2_40

theorem gap7_19_31_6_GL0h2_26 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 6) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL0h1_27 gap7_19_31_6_GL0h2_28

theorem gap7_19_31_6_gtop_1 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_6_GL0h1_2 gap7_19_31_6_GL0h2_26

theorem gap7_19_31_6 : scanGap case7_19_31 6 = true := gap7_19_31_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_wo_8_pl : PLift (testOdd (walkStepPred 14 11 1 111321 204800) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_wo_8 : testOdd (walkStepPred 14 11 1 111321 204800) 8 33 = true := gap7_19_31_14_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_wo_9_pl : PLift (testOdd (walkStepPred 14 11 1 111321 204800) 28 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_wo_9 : testOdd (walkStepPred 14 11 1 111321 204800) 28 49 = true := gap7_19_31_14_wo_9_pl.down

theorem gap7_19_31_14_wc_10 : testOdd (walkStepPred 14 11 1 111321 204800) 36 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_14_wo_8 gap7_19_31_14_wo_9

theorem gap7_19_31_14_w12_7 : walk 14 12 1 (case7_19_31.v+2) 111321 204800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_14_wc_10

theorem gap7_19_31_14_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 111321 || (gapBody3 case7_19_31 14) 111321 204800) = true := or_right_true (or_right_true gap7_19_31_14_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_GL2h2_11_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 14) 29 111321 204800 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_GL2h2_11 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 14) 29 111321 204800 6400 = true := gap7_19_31_14_GL2h2_11_pl.down

theorem gap7_19_31_14_GL2_5 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 14) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_14_GL2h1_6 gap7_19_31_14_GL2h2_11

theorem gap7_19_31_14_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 3591 || (gapV3 case7_19_31 14) 3591 6400) = true := or_right_true gap7_19_31_14_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_GL1h2_12_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 14) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_GL1h2_12 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 14) 29 3591 6400 320 = true := gap7_19_31_14_GL1h2_12_pl.down

theorem gap7_19_31_14_GL1_3 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 14) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_14_GL1h1_4 gap7_19_31_14_GL1h2_12

theorem gap7_19_31_14_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 189 || (gapQ3 case7_19_31 14) 189 320) = true := or_right_true gap7_19_31_14_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_GL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 14) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_GL0h1_14 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 14) 1323 2280) = true := gap7_19_31_14_GL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 9261 || (gapQ3 case7_19_31 14) 9261 16000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 9261 || (gapQ3 case7_19_31 14) 9261 16000) = true := gap7_19_31_14_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_14_GL0h2_17_pl : PLift (powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 14) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_14_GL0h2_17 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 14) 27 9261 16000 40 = true := gap7_19_31_14_GL0h2_17_pl.down

theorem gap7_19_31_14_GL0h2_15 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 14) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_14_GL0h1_16 gap7_19_31_14_GL0h2_17

theorem gap7_19_31_14_GL0h2_13 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 14) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_14_GL0h1_14 gap7_19_31_14_GL0h2_15

theorem gap7_19_31_14_gtop_1 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 14) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_14_GL0h1_2 gap7_19_31_14_GL0h2_13

theorem gap7_19_31_14 : scanGap case7_19_31 14 = true := gap7_19_31_14_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_15_pl : PLift (scanGap case7_19_31 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_15 : scanGap case7_19_31 15 = true := gap7_19_31_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 111321 204800) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_8 : testOdd (walkStepPred 18 11 1 111321 204800) 5 33 = true := gap7_19_31_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_13_pl : PLift (testOdd (walkStepPred 18 10 0 4786803 9011200) 13 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_13 : testOdd (walkStepPred 18 10 0 4786803 9011200) 13 45 = true := gap7_19_31_18_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_14_pl : PLift (testOdd (walkStepPred 18 10 0 4786803 9011200) 28 71 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_14 : testOdd (walkStepPred 18 10 0 4786803 9011200) 28 71 = true := gap7_19_31_18_wo_14_pl.down

theorem gap7_19_31_18_wc_15 : testOdd (walkStepPred 18 10 0 4786803 9011200) 41 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wo_13 gap7_19_31_18_wo_14

theorem gap7_19_31_18_wk_12 : walk 18 11 0 (43+2) 4786803 9011200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_18_wc_15

theorem gap7_19_31_18_wh1_11 : (Nat.ble ((10^21-1)/43+1) 4786803 || walk 18 11 0 (43+2) 4786803 9011200) = true := or_right_true gap7_19_31_18_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wh2_16_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 29 4786803 9011200 204800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wh2_16 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 29 4786803 9011200 204800 = true := gap7_19_31_18_wh2_16_pl.down

theorem gap7_19_31_18_wp43_10 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 0 (43+2)) 30 111321 204800 204800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_wh1_11 gap7_19_31_18_wh2_16

theorem gap7_19_31_18_wo_9 : testOdd (walkStepPred 18 11 1 111321 204800) 1 43 = true := testOdd_one (or_right_true gap7_19_31_18_wp43_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_17_pl : PLift (testOdd (walkStepPred 18 11 1 111321 204800) 1 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_17 : testOdd (walkStepPred 18 11 1 111321 204800) 1 45 = true := gap7_19_31_18_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wh1_20_pl : PLift ((Nat.ble ((10^21-1)/47+1) 5232087 || walk 18 11 0 (47+2) 5232087 9830400) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wh1_20 : (Nat.ble ((10^21-1)/47+1) 5232087 || walk 18 11 0 (47+2) 5232087 9830400) = true := gap7_19_31_18_wh1_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wh2_21_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 29 5232087 9830400 204800 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wh2_21 : powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 29 5232087 9830400 204800 = true := gap7_19_31_18_wh2_21_pl.down

theorem gap7_19_31_18_wp47_19 : powLoop 47 ((10^21-1)/47+1) (walk 18 11 0 (47+2)) 30 111321 204800 204800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_wh1_20 gap7_19_31_18_wh2_21

theorem gap7_19_31_18_wo_18 : testOdd (walkStepPred 18 11 1 111321 204800) 1 47 = true := testOdd_one (or_right_true gap7_19_31_18_wp47_19)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_22_pl : PLift (testOdd (walkStepPred 18 11 1 111321 204800) 5 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_22 : testOdd (walkStepPred 18 11 1 111321 204800) 5 49 = true := gap7_19_31_18_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_23_pl : PLift (testOdd (walkStepPred 18 11 1 111321 204800) 7 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_23 : testOdd (walkStepPred 18 11 1 111321 204800) 7 59 = true := gap7_19_31_18_wo_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_24_pl : PLift (testOdd (walkStepPred 18 11 1 111321 204800) 16 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_24 : testOdd (walkStepPred 18 11 1 111321 204800) 16 73 = true := gap7_19_31_18_wo_24_pl.down

theorem gap7_19_31_18_wc_25 : testOdd (walkStepPred 18 11 1 111321 204800) 6 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wo_8 gap7_19_31_18_wo_9

theorem gap7_19_31_18_wc_26 : testOdd (walkStepPred 18 11 1 111321 204800) 7 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wc_25 gap7_19_31_18_wo_17

theorem gap7_19_31_18_wc_27 : testOdd (walkStepPred 18 11 1 111321 204800) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wc_26 gap7_19_31_18_wo_18

theorem gap7_19_31_18_wc_28 : testOdd (walkStepPred 18 11 1 111321 204800) 13 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wc_27 gap7_19_31_18_wo_22

theorem gap7_19_31_18_wc_29 : testOdd (walkStepPred 18 11 1 111321 204800) 20 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wc_28 gap7_19_31_18_wo_23

theorem gap7_19_31_18_wc_30 : testOdd (walkStepPred 18 11 1 111321 204800) 36 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wc_29 gap7_19_31_18_wo_24

theorem gap7_19_31_18_w12_7 : walk 18 12 1 (case7_19_31.v+2) 111321 204800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_18_wc_30

theorem gap7_19_31_18_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 111321 || (gapBody3 case7_19_31 18) 111321 204800) = true := or_right_true (or_right_true gap7_19_31_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL2h2_31_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 29 111321 204800 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL2h2_31 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 29 111321 204800 6400 = true := gap7_19_31_18_GL2h2_31_pl.down

theorem gap7_19_31_18_GL2_5 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL2h1_6 gap7_19_31_18_GL2h2_31

theorem gap7_19_31_18_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 3591 || (gapV3 case7_19_31 18) 3591 6400) = true := or_right_true gap7_19_31_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL2h1_35_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 2115099 || (gapBody3 case7_19_31 18) 2115099 3901440) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL2h1_35 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 2115099 || (gapBody3 case7_19_31 18) 2115099 3901440) = true := gap7_19_31_18_GL2h1_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL2h2_36_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 29 2115099 3901440 121920 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL2h2_36 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 29 2115099 3901440 121920 = true := gap7_19_31_18_GL2h2_36_pl.down

theorem gap7_19_31_18_GL2_34 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 30 68229 121920 121920 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL2h1_35 gap7_19_31_18_GL2h2_36

theorem gap7_19_31_18_GL1h1_33 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 68229 || (gapV3 case7_19_31 18) 68229 121920) = true := or_right_true gap7_19_31_18_GL2_34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL1h2_37_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 28 68229 121920 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL1h2_37 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 28 68229 121920 320 = true := gap7_19_31_18_GL1h2_37_pl.down

theorem gap7_19_31_18_GL1h2_32 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 29 3591 6400 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL1h1_33 gap7_19_31_18_GL1h2_37

theorem gap7_19_31_18_GL1_3 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL1h1_4 gap7_19_31_18_GL1h2_32

theorem gap7_19_31_18_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 189 || (gapQ3 case7_19_31 18) 189 320) = true := or_right_true gap7_19_31_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL0h1_39_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 18) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL0h1_39 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 1323 || (gapQ3 case7_19_31 18) 1323 2280) = true := gap7_19_31_18_GL0h1_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_47_pl : PLift (testOdd (walkStepPred 18 11 1 5454729 10240000) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_47 : testOdd (walkStepPred 18 11 1 5454729 10240000) 8 33 = true := gap7_19_31_18_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_48_pl : PLift (testOdd (walkStepPred 18 11 1 5454729 10240000) 20 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_48 : testOdd (walkStepPred 18 11 1 5454729 10240000) 20 49 = true := gap7_19_31_18_wo_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_wo_49_pl : PLift (testOdd (walkStepPred 18 11 1 5454729 10240000) 15 89 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_wo_49 : testOdd (walkStepPred 18 11 1 5454729 10240000) 15 89 = true := gap7_19_31_18_wo_49_pl.down

theorem gap7_19_31_18_wc_50 : testOdd (walkStepPred 18 11 1 5454729 10240000) 28 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wo_47 gap7_19_31_18_wo_48

theorem gap7_19_31_18_wc_51 : testOdd (walkStepPred 18 11 1 5454729 10240000) 43 33 = true := testOdd_split_eq (by decide) (by decide) gap7_19_31_18_wc_50 gap7_19_31_18_wo_49

theorem gap7_19_31_18_w12_46 : walk 18 12 1 (case7_19_31.v+2) 5454729 10240000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_31_18_wc_51

theorem gap7_19_31_18_GL2h1_45 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 5454729 || (gapBody3 case7_19_31 18) 5454729 10240000) = true := or_right_true (or_right_true gap7_19_31_18_w12_46)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL2h2_52_pl : PLift (powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 29 5454729 10240000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL2h2_52 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 29 5454729 10240000 320000 = true := gap7_19_31_18_GL2h2_52_pl.down

theorem gap7_19_31_18_GL2_44 : powLoop case7_19_31.v ((10^21-1)/case7_19_31.v+1) (gapBody3 case7_19_31 18) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL2h1_45 gap7_19_31_18_GL2h2_52

theorem gap7_19_31_18_GL1h1_43 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 175959 || (gapV3 case7_19_31 18) 175959 320000) = true := or_right_true gap7_19_31_18_GL2_44

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL1h2_53_pl : PLift (powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL1h2_53 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 29 175959 320000 16000 = true := gap7_19_31_18_GL1h2_53_pl.down

theorem gap7_19_31_18_GL1_42 : powLoop case7_19_31.q ((10^21-1)/case7_19_31.v+1) (gapV3 case7_19_31 18) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL1h1_43 gap7_19_31_18_GL1h2_53

theorem gap7_19_31_18_GL0h1_41 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 9261 || (gapQ3 case7_19_31 18) 9261 16000) = true := or_right_true gap7_19_31_18_GL1_42

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL0h1_55_pl : PLift ((Nat.ble ((10^21-1)/case7_19_31.v+1) 64827 || (gapQ3 case7_19_31 18) 64827 112040) = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL0h1_55 : (Nat.ble ((10^21-1)/case7_19_31.v+1) 64827 || (gapQ3 case7_19_31 18) 64827 112040) = true := gap7_19_31_18_GL0h1_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_18_GL0h2_56_pl : PLift (powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 18) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_18_GL0h2_56 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 18) 26 64827 112040 40 = true := gap7_19_31_18_GL0h2_56_pl.down

theorem gap7_19_31_18_GL0h2_54 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 18) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL0h1_55 gap7_19_31_18_GL0h2_56

theorem gap7_19_31_18_GL0h2_40 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 18) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL0h1_41 gap7_19_31_18_GL0h2_54

theorem gap7_19_31_18_GL0h2_38 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 18) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL0h1_39 gap7_19_31_18_GL0h2_40

theorem gap7_19_31_18_gtop_1 : powLoop case7_19_31.p ((10^21-1)/case7_19_31.v+1) (gapQ3 case7_19_31 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_31_18_GL0h1_2 gap7_19_31_18_GL0h2_38

theorem gap7_19_31_18 : scanGap case7_19_31 18 = true := gap7_19_31_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_31_45_pl : PLift (scanGap case7_19_31 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_31_45 : scanGap case7_19_31 45 = true := gap7_19_31_45_pl.down

theorem scan7_19_31 : ScanOK case7_19_31 := ⟨boot7_19_31, fun z hz => by
  simp only [case7_19_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_31_2
  · exact gap7_19_31_5
  · exact gap7_19_31_6
  · exact gap7_19_31_14
  · exact gap7_19_31_15
  · exact gap7_19_31_18
  · exact gap7_19_31_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_37_pl : PLift (Seeded case7_19_37) := ⟨
  start (g:=42) (k:=138) (n:=47020) (last:=57)
    (L:=[1, 3, 7, 9, 19, 21, 27, 37, 57]) (D:=[63, 111, 133, 171, 189, 259, 333, 399, 513, 703, 777, 999, 1197, 2109, 2331, 3591, 4921, 6327, 6993, 14763]) (by decide +kernel)⟩
theorem seed7_19_37 : Seeded case7_19_37 := seed7_19_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_37_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_37.v+1) 189 || (bootQ3 case7_19_37) 189 320) = true) := ⟨by decide +kernel⟩
theorem boot7_19_37_BL0h1_2 : (Nat.ble ((10^21-1)/case7_19_37.v+1) 189 || (bootQ3 case7_19_37) 189 320) = true := boot7_19_37_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_37_BL0h2_3_pl : PLift (powLoop case7_19_37.p ((10^21-1)/case7_19_37.v+1) (bootQ3 case7_19_37) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem boot7_19_37_BL0h2_3 : powLoop case7_19_37.p ((10^21-1)/case7_19_37.v+1) (bootQ3 case7_19_37) 29 189 320 40 = true := boot7_19_37_BL0h2_3_pl.down

theorem boot7_19_37_btop_1 : powLoop case7_19_37.p ((10^21-1)/case7_19_37.v+1) (bootQ3 case7_19_37) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_37_BL0h1_2 boot7_19_37_BL0h2_3

theorem boot7_19_37 : scanBoot case7_19_37 = true := boot7_19_37_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_2_pl : PLift (scanGap case7_19_37 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_2 : scanGap case7_19_37 2 = true := gap7_19_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_5_pl : PLift (scanGap case7_19_37 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_5 : scanGap case7_19_37 5 = true := gap7_19_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_6_pl : PLift (scanGap case7_19_37 6 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_6 : scanGap case7_19_37 6 = true := gap7_19_37_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_14_pl : PLift (scanGap case7_19_37 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_14 : scanGap case7_19_37 14 = true := gap7_19_37_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_15_pl : PLift (scanGap case7_19_37 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_15 : scanGap case7_19_37 15 = true := gap7_19_37_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_18_pl : PLift (scanGap case7_19_37 18 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_18 : scanGap case7_19_37 18 = true := gap7_19_37_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_37_42_pl : PLift (scanGap case7_19_37 42 = true) := ⟨by decide +kernel⟩
theorem gap7_19_37_42 : scanGap case7_19_37 42 = true := gap7_19_37_42_pl.down

theorem scan7_19_37 : ScanOK case7_19_37 := ⟨boot7_19_37, fun z hz => by
  simp only [case7_19_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_37_2
  · exact gap7_19_37_5
  · exact gap7_19_37_6
  · exact gap7_19_37_14
  · exact gap7_19_37_15
  · exact gap7_19_37_18
  · exact gap7_19_37_42
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_41_pl : PLift (Seeded case7_19_41) := ⟨
  start (g:=18) (k:=109) (n:=51440) (last:=41)
    (L:=[1, 3, 7, 9, 19, 21, 27, 41]) (D:=[57, 63, 123, 133, 171, 189, 287, 369, 399, 513, 779, 861, 1107, 1197, 2337, 2583, 3591, 5453, 7011, 7749, 16359]) (by decide +kernel)⟩
theorem seed7_19_41 : Seeded case7_19_41 := seed7_19_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_41_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_41.v+1) 189 || (bootQ3 case7_19_41) 189 320) = true) := ⟨by decide +kernel⟩
theorem boot7_19_41_BL0h1_2 : (Nat.ble ((10^21-1)/case7_19_41.v+1) 189 || (bootQ3 case7_19_41) 189 320) = true := boot7_19_41_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_41_BL0h2_3_pl : PLift (powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (bootQ3 case7_19_41) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem boot7_19_41_BL0h2_3 : powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (bootQ3 case7_19_41) 29 189 320 40 = true := boot7_19_41_BL0h2_3_pl.down

theorem boot7_19_41_btop_1 : powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (bootQ3 case7_19_41) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_19_41_BL0h1_2 boot7_19_41_BL0h2_3

theorem boot7_19_41 : scanBoot case7_19_41 = true := boot7_19_41_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_2_pl : PLift (scanGap case7_19_41 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_2 : scanGap case7_19_41 2 = true := gap7_19_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_5_pl : PLift (scanGap case7_19_41 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_5 : scanGap case7_19_41 5 = true := gap7_19_41_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_41.v+1) 189 || (gapQ3 case7_19_41 6) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_6_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_41.v+1) 189 || (gapQ3 case7_19_41 6) 189 320) = true := gap7_19_41_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_6_GL0h2_3_pl : PLift (powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (gapQ3 case7_19_41 6) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_6_GL0h2_3 : powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (gapQ3 case7_19_41 6) 29 189 320 40 = true := gap7_19_41_6_GL0h2_3_pl.down

theorem gap7_19_41_6_gtop_1 : powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (gapQ3 case7_19_41 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_41_6_GL0h1_2 gap7_19_41_6_GL0h2_3

theorem gap7_19_41_6 : scanGap case7_19_41 6 = true := gap7_19_41_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_14_pl : PLift (scanGap case7_19_41 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_14 : scanGap case7_19_41 14 = true := gap7_19_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_15_pl : PLift (scanGap case7_19_41 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_15 : scanGap case7_19_41 15 = true := gap7_19_41_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_41.v+1) 189 || (gapQ3 case7_19_41 18) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_18_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_41.v+1) 189 || (gapQ3 case7_19_41 18) 189 320) = true := gap7_19_41_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_41_18_GL0h2_3_pl : PLift (powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (gapQ3 case7_19_41 18) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_41_18_GL0h2_3 : powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (gapQ3 case7_19_41 18) 29 189 320 40 = true := gap7_19_41_18_GL0h2_3_pl.down

theorem gap7_19_41_18_gtop_1 : powLoop case7_19_41.p ((10^21-1)/case7_19_41.v+1) (gapQ3 case7_19_41 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_41_18_GL0h1_2 gap7_19_41_18_GL0h2_3

theorem gap7_19_41_18 : scanGap case7_19_41 18 = true := gap7_19_41_18_gtop_1

theorem scan7_19_41 : ScanOK case7_19_41 := ⟨boot7_19_41, fun z hz => by
  simp only [case7_19_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_41_2
  · exact gap7_19_41_5
  · exact gap7_19_41_6
  · exact gap7_19_41_14
  · exact gap7_19_41_15
  · exact gap7_19_41_18
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_43_pl : PLift (Seeded case7_19_43) := ⟨
  start (g:=45) (k:=141) (n:=53611) (last:=57)
    (L:=[1, 3, 7, 9, 19, 21, 27, 43, 57]) (D:=[63, 129, 133, 171, 189, 301, 387, 399, 513, 817, 903, 1161, 1197, 2451, 2709, 3591, 5719, 7353, 8127, 17157]) (by decide +kernel)⟩
theorem seed7_19_43 : Seeded case7_19_43 := seed7_19_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_43_pl : PLift (scanBoot case7_19_43 = true) := ⟨by decide +kernel⟩
theorem boot7_19_43 : scanBoot case7_19_43 = true := boot7_19_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_2_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 2) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_2_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 2) 189 320) = true := gap7_19_43_2_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_2_GL0h2_3_pl : PLift (powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 2) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_2_GL0h2_3 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 2) 29 189 320 40 = true := gap7_19_43_2_GL0h2_3_pl.down

theorem gap7_19_43_2_gtop_1 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 2) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_2_GL0h1_2 gap7_19_43_2_GL0h2_3

theorem gap7_19_43_2 : scanGap case7_19_43 2 = true := gap7_19_43_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_5_pl : PLift (scanGap case7_19_43 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_5 : scanGap case7_19_43 5 = true := gap7_19_43_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_wo_8_pl : PLift (testOdd (walkStepPred 6 11 1 154413 281600) 7 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_wo_8 : testOdd (walkStepPred 6 11 1 154413 281600) 7 45 = true := gap7_19_43_6_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_wo_9_pl : PLift (testOdd (walkStepPred 6 11 1 154413 281600) 19 59 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_wo_9 : testOdd (walkStepPred 6 11 1 154413 281600) 19 59 = true := gap7_19_43_6_wo_9_pl.down

theorem gap7_19_43_6_wc_10 : testOdd (walkStepPred 6 11 1 154413 281600) 26 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_43_6_wo_8 gap7_19_43_6_wo_9

theorem gap7_19_43_6_w12_7 : walk 6 12 1 (case7_19_43.v+2) 154413 281600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_43_6_wc_10

theorem gap7_19_43_6_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 154413 || (gapBody3 case7_19_43 6) 154413 281600) = true := or_right_true (or_right_true gap7_19_43_6_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_GL2h2_11_pl : PLift (powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 6) 29 154413 281600 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_GL2h2_11 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 6) 29 154413 281600 6400 = true := gap7_19_43_6_GL2h2_11_pl.down

theorem gap7_19_43_6_GL2_5 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 6) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_6_GL2h1_6 gap7_19_43_6_GL2h2_11

theorem gap7_19_43_6_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 3591 || (gapV3 case7_19_43 6) 3591 6400) = true := or_right_true gap7_19_43_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_GL1h2_12_pl : PLift (powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 6) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_GL1h2_12 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 6) 29 3591 6400 320 = true := gap7_19_43_6_GL1h2_12_pl.down

theorem gap7_19_43_6_GL1_3 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_6_GL1h1_4 gap7_19_43_6_GL1h2_12

theorem gap7_19_43_6_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 6) 189 320) = true := or_right_true gap7_19_43_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_GL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 1323 || (gapQ3 case7_19_43 6) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_GL0h1_14 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 1323 || (gapQ3 case7_19_43 6) 1323 2280) = true := gap7_19_43_6_GL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_GL1h1_18_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 175959 || (gapV3 case7_19_43 6) 175959 320000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_GL1h1_18 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 175959 || (gapV3 case7_19_43 6) 175959 320000) = true := gap7_19_43_6_GL1h1_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_GL1h2_19_pl : PLift (powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 6) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_GL1h2_19 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 6) 29 175959 320000 16000 = true := gap7_19_43_6_GL1h2_19_pl.down

theorem gap7_19_43_6_GL1_17 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 6) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_6_GL1h1_18 gap7_19_43_6_GL1h2_19

theorem gap7_19_43_6_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 9261 || (gapQ3 case7_19_43 6) 9261 16000) = true := or_right_true gap7_19_43_6_GL1_17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_6_GL0h2_20_pl : PLift (powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 6) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_6_GL0h2_20 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 6) 27 9261 16000 40 = true := gap7_19_43_6_GL0h2_20_pl.down

theorem gap7_19_43_6_GL0h2_15 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 6) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_6_GL0h1_16 gap7_19_43_6_GL0h2_20

theorem gap7_19_43_6_GL0h2_13 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 6) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_6_GL0h1_14 gap7_19_43_6_GL0h2_15

theorem gap7_19_43_6_gtop_1 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_6_GL0h1_2 gap7_19_43_6_GL0h2_13

theorem gap7_19_43_6 : scanGap case7_19_43 6 = true := gap7_19_43_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_14_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 14) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_14_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 14) 189 320) = true := gap7_19_43_14_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_14_GL0h2_3_pl : PLift (powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 14) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_14_GL0h2_3 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 14) 29 189 320 40 = true := gap7_19_43_14_GL0h2_3_pl.down

theorem gap7_19_43_14_gtop_1 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 14) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_14_GL0h1_2 gap7_19_43_14_GL0h2_3

theorem gap7_19_43_14 : scanGap case7_19_43 14 = true := gap7_19_43_14_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_15_pl : PLift (scanGap case7_19_43 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_15 : scanGap case7_19_43 15 = true := gap7_19_43_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 154413 281600) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_wo_8 : testOdd (walkStepPred 18 11 1 154413 281600) 2 45 = true := gap7_19_43_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_wo_9_pl : PLift (testOdd (walkStepPred 18 11 1 154413 281600) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_wo_9 : testOdd (walkStepPred 18 11 1 154413 281600) 9 49 = true := gap7_19_43_18_wo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_wo_10_pl : PLift (testOdd (walkStepPred 18 11 1 154413 281600) 15 67 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_wo_10 : testOdd (walkStepPred 18 11 1 154413 281600) 15 67 = true := gap7_19_43_18_wo_10_pl.down

theorem gap7_19_43_18_wc_11 : testOdd (walkStepPred 18 11 1 154413 281600) 11 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_43_18_wo_8 gap7_19_43_18_wo_9

theorem gap7_19_43_18_wc_12 : testOdd (walkStepPred 18 11 1 154413 281600) 26 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_43_18_wc_11 gap7_19_43_18_wo_10

theorem gap7_19_43_18_w12_7 : walk 18 12 1 (case7_19_43.v+2) 154413 281600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_43_18_wc_12

theorem gap7_19_43_18_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 154413 || (gapBody3 case7_19_43 18) 154413 281600) = true := or_right_true (or_right_true gap7_19_43_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL2h2_13_pl : PLift (powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 18) 29 154413 281600 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL2h2_13 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 18) 29 154413 281600 6400 = true := gap7_19_43_18_GL2h2_13_pl.down

theorem gap7_19_43_18_GL2_5 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 18) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL2h1_6 gap7_19_43_18_GL2h2_13

theorem gap7_19_43_18_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 3591 || (gapV3 case7_19_43 18) 3591 6400) = true := or_right_true gap7_19_43_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL1h2_14_pl : PLift (powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 18) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL1h2_14 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 18) 29 3591 6400 320 = true := gap7_19_43_18_GL1h2_14_pl.down

theorem gap7_19_43_18_GL1_3 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 18) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL1h1_4 gap7_19_43_18_GL1h2_14

theorem gap7_19_43_18_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 18) 189 320) = true := or_right_true gap7_19_43_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 1323 || (gapQ3 case7_19_43 18) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 1323 || (gapQ3 case7_19_43 18) 1323 2280) = true := gap7_19_43_18_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL2h1_22_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 7566237 || (gapBody3 case7_19_43 18) 7566237 14080000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL2h1_22 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 7566237 || (gapBody3 case7_19_43 18) 7566237 14080000) = true := gap7_19_43_18_GL2h1_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL2h2_23_pl : PLift (powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 18) 29 7566237 14080000 320000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL2h2_23 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 18) 29 7566237 14080000 320000 = true := gap7_19_43_18_GL2h2_23_pl.down

theorem gap7_19_43_18_GL2_21 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 18) 30 175959 320000 320000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL2h1_22 gap7_19_43_18_GL2h2_23

theorem gap7_19_43_18_GL1h1_20 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 175959 || (gapV3 case7_19_43 18) 175959 320000) = true := or_right_true gap7_19_43_18_GL2_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL1h2_24_pl : PLift (powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 18) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL1h2_24 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 18) 29 175959 320000 16000 = true := gap7_19_43_18_GL1h2_24_pl.down

theorem gap7_19_43_18_GL1_19 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 18) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL1h1_20 gap7_19_43_18_GL1h2_24

theorem gap7_19_43_18_GL0h1_18 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 9261 || (gapQ3 case7_19_43 18) 9261 16000) = true := or_right_true gap7_19_43_18_GL1_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_18_GL0h2_25_pl : PLift (powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 18) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_18_GL0h2_25 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 18) 27 9261 16000 40 = true := gap7_19_43_18_GL0h2_25_pl.down

theorem gap7_19_43_18_GL0h2_17 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 18) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL0h1_18 gap7_19_43_18_GL0h2_25

theorem gap7_19_43_18_GL0h2_15 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 18) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL0h1_16 gap7_19_43_18_GL0h2_17

theorem gap7_19_43_18_gtop_1 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_18_GL0h1_2 gap7_19_43_18_GL0h2_15

theorem gap7_19_43_18 : scanGap case7_19_43 18 = true := gap7_19_43_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_wo_8_pl : PLift (testOdd (walkStepPred 42 11 1 154413 281600) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_wo_8 : testOdd (walkStepPred 42 11 1 154413 281600) 2 45 = true := gap7_19_43_42_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_wo_9_pl : PLift (testOdd (walkStepPred 42 11 1 154413 281600) 12 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_wo_9 : testOdd (walkStepPred 42 11 1 154413 281600) 12 49 = true := gap7_19_43_42_wo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_wo_10_pl : PLift (testOdd (walkStepPred 42 11 1 154413 281600) 12 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_wo_10 : testOdd (walkStepPred 42 11 1 154413 281600) 12 73 = true := gap7_19_43_42_wo_10_pl.down

theorem gap7_19_43_42_wc_11 : testOdd (walkStepPred 42 11 1 154413 281600) 14 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_43_42_wo_8 gap7_19_43_42_wo_9

theorem gap7_19_43_42_wc_12 : testOdd (walkStepPred 42 11 1 154413 281600) 26 45 = true := testOdd_split_eq (by decide) (by decide) gap7_19_43_42_wc_11 gap7_19_43_42_wo_10

theorem gap7_19_43_42_w12_7 : walk 42 12 1 (case7_19_43.v+2) 154413 281600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_43_42_wc_12

theorem gap7_19_43_42_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 154413 || (gapBody3 case7_19_43 42) 154413 281600) = true := or_right_true (or_right_true gap7_19_43_42_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_GL2h2_13_pl : PLift (powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 42) 29 154413 281600 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_GL2h2_13 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 42) 29 154413 281600 6400 = true := gap7_19_43_42_GL2h2_13_pl.down

theorem gap7_19_43_42_GL2_5 : powLoop case7_19_43.v ((10^21-1)/case7_19_43.v+1) (gapBody3 case7_19_43 42) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_42_GL2h1_6 gap7_19_43_42_GL2h2_13

theorem gap7_19_43_42_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 3591 || (gapV3 case7_19_43 42) 3591 6400) = true := or_right_true gap7_19_43_42_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_GL1h2_14_pl : PLift (powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 42) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_GL1h2_14 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 42) 29 3591 6400 320 = true := gap7_19_43_42_GL1h2_14_pl.down

theorem gap7_19_43_42_GL1_3 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 42) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_42_GL1h1_4 gap7_19_43_42_GL1h2_14

theorem gap7_19_43_42_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 189 || (gapQ3 case7_19_43 42) 189 320) = true := or_right_true gap7_19_43_42_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 1323 || (gapQ3 case7_19_43 42) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 1323 || (gapQ3 case7_19_43 42) 1323 2280) = true := gap7_19_43_42_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_GL1h1_20_pl : PLift ((Nat.ble ((10^21-1)/case7_19_43.v+1) 175959 || (gapV3 case7_19_43 42) 175959 320000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_GL1h1_20 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 175959 || (gapV3 case7_19_43 42) 175959 320000) = true := gap7_19_43_42_GL1h1_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_GL1h2_21_pl : PLift (powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 42) 29 175959 320000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_GL1h2_21 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 42) 29 175959 320000 16000 = true := gap7_19_43_42_GL1h2_21_pl.down

theorem gap7_19_43_42_GL1_19 : powLoop case7_19_43.q ((10^21-1)/case7_19_43.v+1) (gapV3 case7_19_43 42) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_42_GL1h1_20 gap7_19_43_42_GL1h2_21

theorem gap7_19_43_42_GL0h1_18 : (Nat.ble ((10^21-1)/case7_19_43.v+1) 9261 || (gapQ3 case7_19_43 42) 9261 16000) = true := or_right_true gap7_19_43_42_GL1_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_42_GL0h2_22_pl : PLift (powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 42) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_42_GL0h2_22 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 42) 27 9261 16000 40 = true := gap7_19_43_42_GL0h2_22_pl.down

theorem gap7_19_43_42_GL0h2_17 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 42) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_42_GL0h1_18 gap7_19_43_42_GL0h2_22

theorem gap7_19_43_42_GL0h2_15 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 42) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_42_GL0h1_16 gap7_19_43_42_GL0h2_17

theorem gap7_19_43_42_gtop_1 : powLoop case7_19_43.p ((10^21-1)/case7_19_43.v+1) (gapQ3 case7_19_43 42) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_43_42_GL0h1_2 gap7_19_43_42_GL0h2_15

theorem gap7_19_43_42 : scanGap case7_19_43 42 = true := gap7_19_43_42_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_43_45_pl : PLift (scanGap case7_19_43 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_43_45 : scanGap case7_19_43 45 = true := gap7_19_43_45_pl.down

theorem scan7_19_43 : ScanOK case7_19_43 := ⟨boot7_19_43, fun z hz => by
  simp only [case7_19_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_43_2
  · exact gap7_19_43_5
  · exact gap7_19_43_6
  · exact gap7_19_43_14
  · exact gap7_19_43_15
  · exact gap7_19_43_18
  · exact gap7_19_43_42
  · exact gap7_19_43_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_47_pl : PLift (Seeded case7_19_47) := ⟨
  start (g:=45) (k:=145) (n:=58007) (last:=57)
    (L:=[1, 3, 7, 9, 19, 21, 27, 47, 57]) (D:=[63, 133, 141, 171, 189, 329, 399, 423, 513, 893, 987, 1197, 1269, 2679, 2961, 3591, 6251, 8037, 8883, 18753]) (by decide +kernel)⟩
theorem seed7_19_47 : Seeded case7_19_47 := seed7_19_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_47_pl : PLift (scanBoot case7_19_47 = true) := ⟨by decide +kernel⟩
theorem boot7_19_47 : scanBoot case7_19_47 = true := boot7_19_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_2_pl : PLift (scanGap case7_19_47 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_2 : scanGap case7_19_47 2 = true := gap7_19_47_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_5_pl : PLift (scanGap case7_19_47 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_5 : scanGap case7_19_47 5 = true := gap7_19_47_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_47.v+1) 189 || (gapQ3 case7_19_47 6) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_6_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 189 || (gapQ3 case7_19_47 6) 189 320) = true := gap7_19_47_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_6_GL0h2_3_pl : PLift (powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 6) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_6_GL0h2_3 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 6) 29 189 320 40 = true := gap7_19_47_6_GL0h2_3_pl.down

theorem gap7_19_47_6_gtop_1 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_6_GL0h1_2 gap7_19_47_6_GL0h2_3

theorem gap7_19_47_6 : scanGap case7_19_47 6 = true := gap7_19_47_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_14_pl : PLift (scanGap case7_19_47 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_14 : scanGap case7_19_47 14 = true := gap7_19_47_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_15_pl : PLift (scanGap case7_19_47 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_15 : scanGap case7_19_47 15 = true := gap7_19_47_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 168777 307200) 12 49 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_wo_8 : testOdd (walkStepPred 18 11 1 168777 307200) 12 49 = true := gap7_19_47_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_wo_9_pl : PLift (testOdd (walkStepPred 18 11 1 168777 307200) 12 73 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_wo_9 : testOdd (walkStepPred 18 11 1 168777 307200) 12 73 = true := gap7_19_47_18_wo_9_pl.down

theorem gap7_19_47_18_wc_10 : testOdd (walkStepPred 18 11 1 168777 307200) 24 49 = true := testOdd_split_eq (by decide) (by decide) gap7_19_47_18_wo_8 gap7_19_47_18_wo_9

theorem gap7_19_47_18_w12_7 : walk 18 12 1 (case7_19_47.v+2) 168777 307200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_19_47_18_wc_10

theorem gap7_19_47_18_GL2h1_6 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 168777 || (gapBody3 case7_19_47 18) 168777 307200) = true := or_right_true (or_right_true gap7_19_47_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_GL2h2_11_pl : PLift (powLoop case7_19_47.v ((10^21-1)/case7_19_47.v+1) (gapBody3 case7_19_47 18) 29 168777 307200 6400 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_GL2h2_11 : powLoop case7_19_47.v ((10^21-1)/case7_19_47.v+1) (gapBody3 case7_19_47 18) 29 168777 307200 6400 = true := gap7_19_47_18_GL2h2_11_pl.down

theorem gap7_19_47_18_GL2_5 : powLoop case7_19_47.v ((10^21-1)/case7_19_47.v+1) (gapBody3 case7_19_47 18) 30 3591 6400 6400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_18_GL2h1_6 gap7_19_47_18_GL2h2_11

theorem gap7_19_47_18_GL1h1_4 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 3591 || (gapV3 case7_19_47 18) 3591 6400) = true := or_right_true gap7_19_47_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_GL1h2_12_pl : PLift (powLoop case7_19_47.q ((10^21-1)/case7_19_47.v+1) (gapV3 case7_19_47 18) 29 3591 6400 320 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_GL1h2_12 : powLoop case7_19_47.q ((10^21-1)/case7_19_47.v+1) (gapV3 case7_19_47 18) 29 3591 6400 320 = true := gap7_19_47_18_GL1h2_12_pl.down

theorem gap7_19_47_18_GL1_3 : powLoop case7_19_47.q ((10^21-1)/case7_19_47.v+1) (gapV3 case7_19_47 18) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_18_GL1h1_4 gap7_19_47_18_GL1h2_12

theorem gap7_19_47_18_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 189 || (gapQ3 case7_19_47 18) 189 320) = true := or_right_true gap7_19_47_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_GL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/case7_19_47.v+1) 1323 || (gapQ3 case7_19_47 18) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_GL0h1_14 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 1323 || (gapQ3 case7_19_47 18) 1323 2280) = true := gap7_19_47_18_GL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case7_19_47.v+1) 9261 || (gapQ3 case7_19_47 18) 9261 16000) = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_GL0h1_16 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 9261 || (gapQ3 case7_19_47 18) 9261 16000) = true := gap7_19_47_18_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_18_GL0h2_17_pl : PLift (powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 18) 27 9261 16000 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_18_GL0h2_17 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 18) 27 9261 16000 40 = true := gap7_19_47_18_GL0h2_17_pl.down

theorem gap7_19_47_18_GL0h2_15 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 18) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_18_GL0h1_16 gap7_19_47_18_GL0h2_17

theorem gap7_19_47_18_GL0h2_13 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 18) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_18_GL0h1_14 gap7_19_47_18_GL0h2_15

theorem gap7_19_47_18_gtop_1 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_18_GL0h1_2 gap7_19_47_18_GL0h2_13

theorem gap7_19_47_18 : scanGap case7_19_47 18 = true := gap7_19_47_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_42_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case7_19_47.v+1) 189 || (gapQ3 case7_19_47 42) 189 320) = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_42_GL0h1_2 : (Nat.ble ((10^21-1)/case7_19_47.v+1) 189 || (gapQ3 case7_19_47 42) 189 320) = true := gap7_19_47_42_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_42_GL0h2_3_pl : PLift (powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 42) 29 189 320 40 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_42_GL0h2_3 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 42) 29 189 320 40 = true := gap7_19_47_42_GL0h2_3_pl.down

theorem gap7_19_47_42_gtop_1 : powLoop case7_19_47.p ((10^21-1)/case7_19_47.v+1) (gapQ3 case7_19_47 42) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_19_47_42_GL0h1_2 gap7_19_47_42_GL0h2_3

theorem gap7_19_47_42 : scanGap case7_19_47 42 = true := gap7_19_47_42_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_47_45_pl : PLift (scanGap case7_19_47 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_47_45 : scanGap case7_19_47 45 = true := gap7_19_47_45_pl.down

theorem scan7_19_47 : ScanOK case7_19_47 := ⟨boot7_19_47, fun z hz => by
  simp only [case7_19_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_47_2
  · exact gap7_19_47_5
  · exact gap7_19_47_6
  · exact gap7_19_47_14
  · exact gap7_19_47_15
  · exact gap7_19_47_18
  · exact gap7_19_47_42
  · exact gap7_19_47_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_53_pl : PLift (Seeded case7_19_53) := ⟨
  start (g:=45) (k:=151) (n:=64601) (last:=57)
    (L:=[1, 3, 7, 9, 19, 21, 27, 53, 57]) (D:=[63, 133, 159, 171, 189, 371, 399, 477, 513, 1007, 1113, 1197, 1431, 3021, 3339, 3591, 7049, 9063, 10017, 21147]) (by decide +kernel)⟩
theorem seed7_19_53 : Seeded case7_19_53 := seed7_19_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_53_pl : PLift (scanBoot case7_19_53 = true) := ⟨by decide +kernel⟩
theorem boot7_19_53 : scanBoot case7_19_53 = true := boot7_19_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_2_pl : PLift (scanGap case7_19_53 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_2 : scanGap case7_19_53 2 = true := gap7_19_53_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_5_pl : PLift (scanGap case7_19_53 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_5 : scanGap case7_19_53 5 = true := gap7_19_53_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_6_pl : PLift (scanGap case7_19_53 6 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_6 : scanGap case7_19_53 6 = true := gap7_19_53_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_14_pl : PLift (scanGap case7_19_53 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_14 : scanGap case7_19_53 14 = true := gap7_19_53_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_15_pl : PLift (scanGap case7_19_53 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_15 : scanGap case7_19_53 15 = true := gap7_19_53_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_18_pl : PLift (scanGap case7_19_53 18 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_18 : scanGap case7_19_53 18 = true := gap7_19_53_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_42_pl : PLift (scanGap case7_19_53 42 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_42 : scanGap case7_19_53 42 = true := gap7_19_53_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_53_45_pl : PLift (scanGap case7_19_53 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_53_45 : scanGap case7_19_53 45 = true := gap7_19_53_45_pl.down

theorem scan7_19_53 : ScanOK case7_19_53 := ⟨boot7_19_53, fun z hz => by
  simp only [case7_19_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_53_2
  · exact gap7_19_53_5
  · exact gap7_19_53_6
  · exact gap7_19_53_14
  · exact gap7_19_53_15
  · exact gap7_19_53_18
  · exact gap7_19_53_42
  · exact gap7_19_53_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_59_pl : PLift (Seeded case7_19_59) := ⟨
  start (g:=45) (k:=157) (n:=71195) (last:=59)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 59]) (D:=[63, 133, 171, 177, 189, 399, 413, 513, 531, 1121, 1197, 1239, 1593, 3363, 3591, 3717, 7847, 10089, 11151, 23541]) (by decide +kernel)⟩
theorem seed7_19_59 : Seeded case7_19_59 := seed7_19_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_59_pl : PLift (scanBoot case7_19_59 = true) := ⟨by decide +kernel⟩
theorem boot7_19_59 : scanBoot case7_19_59 = true := boot7_19_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_2_pl : PLift (scanGap case7_19_59 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_2 : scanGap case7_19_59 2 = true := gap7_19_59_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_5_pl : PLift (scanGap case7_19_59 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_5 : scanGap case7_19_59 5 = true := gap7_19_59_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_6_pl : PLift (scanGap case7_19_59 6 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_6 : scanGap case7_19_59 6 = true := gap7_19_59_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_14_pl : PLift (scanGap case7_19_59 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_14 : scanGap case7_19_59 14 = true := gap7_19_59_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_15_pl : PLift (scanGap case7_19_59 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_15 : scanGap case7_19_59 15 = true := gap7_19_59_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_18_pl : PLift (scanGap case7_19_59 18 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_18 : scanGap case7_19_59 18 = true := gap7_19_59_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_42_pl : PLift (scanGap case7_19_59 42 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_42 : scanGap case7_19_59 42 = true := gap7_19_59_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_59_45_pl : PLift (scanGap case7_19_59 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_59_45 : scanGap case7_19_59 45 = true := gap7_19_59_45_pl.down

theorem scan7_19_59 : ScanOK case7_19_59 := ⟨boot7_19_59, fun z hz => by
  simp only [case7_19_59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_59_2
  · exact gap7_19_59_5
  · exact gap7_19_59_6
  · exact gap7_19_59_14
  · exact gap7_19_59_15
  · exact gap7_19_59_18
  · exact gap7_19_59_42
  · exact gap7_19_59_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_61_pl : PLift (Seeded case7_19_61) := ⟨
  start (g:=45) (k:=159) (n:=73393) (last:=61)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 61]) (D:=[63, 133, 171, 183, 189, 399, 427, 513, 549, 1159, 1197, 1281, 1647, 3477, 3591, 3843, 8113, 10431, 11529, 24339]) (by decide +kernel)⟩
theorem seed7_19_61 : Seeded case7_19_61 := seed7_19_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_61_pl : PLift (scanBoot case7_19_61 = true) := ⟨by decide +kernel⟩
theorem boot7_19_61 : scanBoot case7_19_61 = true := boot7_19_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_2_pl : PLift (scanGap case7_19_61 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_2 : scanGap case7_19_61 2 = true := gap7_19_61_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_5_pl : PLift (scanGap case7_19_61 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_5 : scanGap case7_19_61 5 = true := gap7_19_61_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_6_pl : PLift (scanGap case7_19_61 6 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_6 : scanGap case7_19_61 6 = true := gap7_19_61_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_14_pl : PLift (scanGap case7_19_61 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_14 : scanGap case7_19_61 14 = true := gap7_19_61_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_15_pl : PLift (scanGap case7_19_61 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_15 : scanGap case7_19_61 15 = true := gap7_19_61_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_18_pl : PLift (scanGap case7_19_61 18 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_18 : scanGap case7_19_61 18 = true := gap7_19_61_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_42_pl : PLift (scanGap case7_19_61 42 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_42 : scanGap case7_19_61 42 = true := gap7_19_61_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_61_45_pl : PLift (scanGap case7_19_61 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_61_45 : scanGap case7_19_61 45 = true := gap7_19_61_45_pl.down

theorem scan7_19_61 : ScanOK case7_19_61 := ⟨boot7_19_61, fun z hz => by
  simp only [case7_19_61, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_61_2
  · exact gap7_19_61_5
  · exact gap7_19_61_6
  · exact gap7_19_61_14
  · exact gap7_19_61_15
  · exact gap7_19_61_18
  · exact gap7_19_61_42
  · exact gap7_19_61_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_67_pl : PLift (Seeded case7_19_67) := ⟨
  start (g:=45) (k:=161) (n:=79987) (last:=63)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 63]) (D:=[67, 133, 171, 189, 201, 399, 469, 513, 603, 1197, 1273, 1407, 1809, 3591, 3819, 4221, 8911, 11457, 12663, 26733]) (by decide +kernel)⟩
theorem seed7_19_67 : Seeded case7_19_67 := seed7_19_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_67_pl : PLift (scanBoot case7_19_67 = true) := ⟨by decide +kernel⟩
theorem boot7_19_67 : scanBoot case7_19_67 = true := boot7_19_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_2_pl : PLift (scanGap case7_19_67 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_2 : scanGap case7_19_67 2 = true := gap7_19_67_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_5_pl : PLift (scanGap case7_19_67 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_5 : scanGap case7_19_67 5 = true := gap7_19_67_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_6_pl : PLift (scanGap case7_19_67 6 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_6 : scanGap case7_19_67 6 = true := gap7_19_67_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_14_pl : PLift (scanGap case7_19_67 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_14 : scanGap case7_19_67 14 = true := gap7_19_67_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_15_pl : PLift (scanGap case7_19_67 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_15 : scanGap case7_19_67 15 = true := gap7_19_67_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_18_pl : PLift (scanGap case7_19_67 18 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_18 : scanGap case7_19_67 18 = true := gap7_19_67_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_42_pl : PLift (scanGap case7_19_67 42 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_42 : scanGap case7_19_67 42 = true := gap7_19_67_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_67_45_pl : PLift (scanGap case7_19_67 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_67_45 : scanGap case7_19_67 45 = true := gap7_19_67_45_pl.down

theorem scan7_19_67 : ScanOK case7_19_67 := ⟨boot7_19_67, fun z hz => by
  simp only [case7_19_67, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_67_2
  · exact gap7_19_67_5
  · exact gap7_19_67_6
  · exact gap7_19_67_14
  · exact gap7_19_67_15
  · exact gap7_19_67_18
  · exact gap7_19_67_42
  · exact gap7_19_67_45
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_19_71_pl : PLift (Seeded case7_19_71) := ⟨
  start (g:=45) (k:=161) (n:=84383) (last:=63)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 63]) (D:=[71, 133, 171, 189, 213, 399, 497, 513, 639, 1197, 1349, 1491, 1917, 3591, 4047, 4473, 9443, 12141, 13419, 28329]) (by decide +kernel)⟩
theorem seed7_19_71 : Seeded case7_19_71 := seed7_19_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_19_71_pl : PLift (scanBoot case7_19_71 = true) := ⟨by decide +kernel⟩
theorem boot7_19_71 : scanBoot case7_19_71 = true := boot7_19_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_2_pl : PLift (scanGap case7_19_71 2 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_2 : scanGap case7_19_71 2 = true := gap7_19_71_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_5_pl : PLift (scanGap case7_19_71 5 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_5 : scanGap case7_19_71 5 = true := gap7_19_71_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_6_pl : PLift (scanGap case7_19_71 6 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_6 : scanGap case7_19_71 6 = true := gap7_19_71_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_14_pl : PLift (scanGap case7_19_71 14 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_14 : scanGap case7_19_71 14 = true := gap7_19_71_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_15_pl : PLift (scanGap case7_19_71 15 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_15 : scanGap case7_19_71 15 = true := gap7_19_71_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_18_pl : PLift (scanGap case7_19_71 18 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_18 : scanGap case7_19_71 18 = true := gap7_19_71_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_42_pl : PLift (scanGap case7_19_71 42 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_42 : scanGap case7_19_71 42 = true := gap7_19_71_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_19_71_45_pl : PLift (scanGap case7_19_71 45 = true) := ⟨by decide +kernel⟩
theorem gap7_19_71_45 : scanGap case7_19_71 45 = true := gap7_19_71_45_pl.down

theorem scan7_19_71 : ScanOK case7_19_71 := ⟨boot7_19_71, fun z hz => by
  simp only [case7_19_71, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_19_71_2
  · exact gap7_19_71_5
  · exact gap7_19_71_6
  · exact gap7_19_71_14
  · exact gap7_19_71_15
  · exact gap7_19_71_18
  · exact gap7_19_71_42
  · exact gap7_19_71_45
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed7_19_23, scan7_19_23⟩, ⟨⟨seed7_19_29, scan7_19_29⟩, ⟨⟨seed7_19_31, scan7_19_31⟩, ⟨⟨seed7_19_37, scan7_19_37⟩, ⟨⟨seed7_19_41, scan7_19_41⟩, ⟨⟨seed7_19_43, scan7_19_43⟩, ⟨⟨seed7_19_47, scan7_19_47⟩, ⟨⟨seed7_19_53, scan7_19_53⟩, ⟨⟨seed7_19_59, scan7_19_59⟩, ⟨⟨seed7_19_61, scan7_19_61⟩, ⟨⟨seed7_19_67, scan7_19_67⟩, ⟨⟨seed7_19_71, scan7_19_71⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro b q exp3 hn5b h7b hn11b hn13b hn17b h19b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b h7b hn11b hn13b hn17b h19b bound odd abundant primitive card)
