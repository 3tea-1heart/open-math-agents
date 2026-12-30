import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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



def bootFrac (num den capB L : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i + 1, b, m, s =>
    (Nat.ble capB m || Nat.ble (2 * m) s) ||
    ((Nat.ble (den * s + 2 * L * num) (den * 2 * m) || Nat.ble (num * ceiling m (s / (2 * m - s) + 1 + 1) L) (den * m)) &&
     testRange b (min (capB / m + 1) (ceiling m (s / (2 * m - s) + 1 + 1) L)) fun t =>
       !(rough t) || powers t capB m s (bootFrac num den capB L i (t + 2)))

def bootFracStep (num den capB L i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t capB m s (bootFrac num den capB L i (t + 2))

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m * p) || f (m * p) (s * p + s₀)) = true)
    (h2 : powLoop p cap f k (m * p) (s * p + s₀) s₀ = true) :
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

theorem bootFrac_from_testOdd {num den capB L i b m s count start : ℕ}
    (hpre : (Nat.ble (den * s + 2 * L * num) (den * 2 * m) || Nat.ble (num * ceiling m (s / (2 * m - s) + 1 + 1) L) (den * m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (capB / m + 1) (ceiling m (s / (2 * m - s) + 1 + 1) L) - start + 1) / 2) = count)
    (hodd : testOdd (bootFracStep num den capB L i m s) count start = true) :
    bootFrac num den capB L (i + 1) b m s = true := by
  have hr : testRange b (min (capB / m + 1) (ceiling m (s / (2 * m - s) + 1 + 1) L))
      (fun t => !(rough t) || powers t capB m s (bootFrac num den capB L i (t + 2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold bootFrac; rw [hpre, hr]; simp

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



def divs315 : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]
def divs315p : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

def ok315 (a : ℕ) : Bool :=
  decide (a ≤ 624 ∧ a ≠ 2 ∧ a ≠ 307 ∧ (a < 310 ∨ 314 < a) ∧ a ≠ 317 ∧ a ≠ 622)

def ok315p (a : ℕ) : Bool :=
  decide (a ≤ 309 ∧ a ≠ 2 ∧ a ≠ 307)

private def choices32 : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices32 L; bits ||| (bits <<< d)

private def possible32 (L : List ℕ) (z : ℕ) := (choices32 L).testBit z

private theorem possible32_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible32 L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible32, choices32, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible32, choices32, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def ok315_pl : PLift (divs315.Nodup ∧ (∀ d ∈ divs315, d ∣ 315) ∧
    (List.range 625).all (fun z => !ok315 z || possible32 divs315 z) = true) := ⟨by decide +kernel⟩

private def ok315p_pl : PLift (divs315p.Nodup ∧ (∀ d ∈ divs315p, d ∣ 315 ∧ d < 315) ∧
    (List.range 310).all (fun z => !ok315p z || possible32 divs315p z) = true) := ⟨by decide +kernel⟩

theorem ok315_sound {a : ℕ} (h : ok315 a = true) :
    ∃ T ⊆ (315 : ℕ).divisors, ∑ x ∈ T, x = a := by
  obtain ⟨hn, hd, hall⟩ := ok315_pl.down
  have ha_le : a ≤ 624 := by unfold ok315 at h; simp only [decide_eq_true_eq] at h; exact h.1
  have h0 := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
  simp only [h, Bool.not_true, Bool.false_or] at h0
  obtain ⟨T, hT, eT⟩ := possible32_sound hn h0
  exact ⟨T, fun x hx => Nat.mem_divisors.mpr ⟨hd x (List.mem_toFinset.mp (hT hx)), by decide⟩, eT⟩

theorem ok315p_sound {a : ℕ} (h : ok315p a = true) :
    ∃ T ⊆ (315 : ℕ).properDivisors, ∑ x ∈ T, x = a := by
  obtain ⟨hn, hd, hall⟩ := ok315p_pl.down
  have ha_le : a ≤ 309 := by unfold ok315p at h; simp only [decide_eq_true_eq] at h; exact h.1
  have h0 := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
  simp only [h, Bool.not_true, Bool.false_or] at h0
  obtain ⟨T, hT, eT⟩ := possible32_sound hn h0
  exact ⟨T, fun x hx => Nat.mem_properDivisors.mpr (hd x (List.mem_toFinset.mp (hT hx))), eT⟩

theorem bootFrac_bound {num den capB L b m s i : ℕ} (ok : bootFrac num den capB L i b m s = true) (df : s < 2 * m) (h : m < capB) :
    den * s + 2 * L * num ≤ den * 2 * m ∨ num * ceiling m (s / (2 * m - s) + 1 + 1) L ≤ den * m := by
  cases i with
  | zero => simp [bootFrac] at ok
  | succ i =>
    simp only [bootFrac, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootFrac_extend {num den capB L b m s i t e : ℕ} (ok : bootFrac num den capB L i b m s = true) (df : s < 2 * m)
    (h : m < capB) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (hcap_le : capB ≤ 10^21) (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) L) (le : m * t ^ e < capB) :
    bootFrac num den capB L (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [bootFrac] at ok
  | succ i =>
    simp only [bootFrac, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ capB / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp hcap_le le (v.resolve_left nt)

theorem widthFrac {num den capB L m s t e b i : ℕ} {xs : Coordinates}
    (hnum_pos : 0 < num) (hden_pos : 0 < den) (hcap : num * 10^21 ≤ den * capB * capB)
    (ok : m < capB → bootFrac num den capB L i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ L) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : num * t ≤ den * m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  by_contra! bad
  have h : m < capB := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have h1 : den * capB ≤ num * number ((t, e) :: xs) := by
      have hdm : den * capB ≤ den * m := Nat.mul_le_mul_left den big
      have hnt : num * t ≤ num * number ((t, e) :: xs) := Nat.mul_le_mul_left num t1
      omega
    have h2 : (den * capB) * capB ≤ (num * number ((t, e) :: xs)) * m := Nat.mul_le_mul h1 big
    have h3 : (num * number ((t, e) :: xs)) * m = num * (m * number ((t, e) :: xs)) := by ring
    have h4 : num * (m * number ((t, e) :: xs)) < num * 10^21 := Nat.mul_lt_mul_of_pos_left nlt hnum_pos
    omega
  rcases bootFrac_bound (ok h) df h with bound | hceil
  · have d : 2 * L * num ≤ den * (2 * m - s) := by
      have h1 : den * (2 * m - s) + den * s = den * (2 * m) := by rw [← Nat.mul_add, Nat.sub_add_cancel df.le]
      have h2 : den * 2 * m = den * (2 * m) := by ring
      omega
    have hdt : 2 * L * num * t ≤ den * (2 * m - s) * t := Nat.mul_le_mul_right t d
    have hslope_den : den * (2 * m - s) * t < den * (2 * m * (xs.length + 1)) := by
      have h1 : den * (2 * m - s) * t = den * ((2 * m - s) * t) := by ring
      rw [h1]; exact Nat.mul_lt_mul_of_pos_left slope' hden_pos
    have hlen_m : den * (2 * m * (xs.length + 1)) ≤ den * (2 * m * L) :=
      Nat.mul_le_mul_left den (Nat.mul_le_mul_left (2 * m) len)
    have hbad_L : 2 * L * (den * m) < 2 * L * (num * t) := by
      have hLpos : 0 < 2 * L := by omega
      exact Nat.mul_lt_mul_of_pos_left bad hLpos
    have eq1 : 2 * L * (den * m) = den * (2 * m * L) := by ring
    have eq2 : 2 * L * (num * t) = 2 * L * num * t := by ring
    omega
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : num * t ≤ num * ceiling m (s / (2 * m - s) + 1 + 1) L := Nat.mul_le_mul_left num cup.le
    omega

theorem cofactor_facts_315 {n : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, 1) :: (7, 1) :: xs) :
    n = 315 * number xs ∧
    (∑ d ∈ n.divisors, d) = 624 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, 1) :: (7, 1) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, 1) :: (7, 1) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 315 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * number xs)) = 315 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 624 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 1 * (powerSum 7 1 * divisorSum xs)) =
      ∑ d ∈ (3^2 * (5^1 * (7^1 * number xs))).divisors, d at h
    have hn' : 3^2 * (5^1 * (7^1 * number xs)) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide, show powerSum 5 1 = 6 by decide, show powerSum 7 1 = 8 by decide] at h
    linarith [show 13 * (6 * (8 * divisorSum xs)) = 624 * divisorSum xs by ring]
  let M := number ((5, 1) :: (7, 1) :: xs)
  let S := divisorSum ((5, 1) :: (7, 1) :: xs)
  have hM_eq : M = 35 * number xs := by dsimp [M, number_cons]; ring
  have hS_eq : S = 48 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons, show powerSum 5 1 = 6 by decide, show powerSum 7 1 = 8 by decide]; ring
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, 1) :: (7, 1) :: xs)
  have hd3_eq : n = 3 * d3 := by rw [nEq]; dsimp [d3, number_cons]; ring
  have prop3 : d3 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hd3_eq]
    exact ⟨dvd_mul_left d3 3, by have : 0 < d3 := number_pos validPrev3.1; omega⟩
  have def3 := (deficient_iff_divisorSum_lt validPrev3).mp (hprim d3 prop3)
  change powerSum 3 1 * S < 2 * (3^1 * M) at def3
  rw [show powerSum 3 1 = 4 by decide, pow_one] at def3
  have hM_n : n = 9 * M := by rw [nEq, hM_eq]; ring
  have hsig_S : (∑ d ∈ n.divisors, d) = 13 * S := by rw [sigmaEq, hS_eq]; ring
  refine ⟨nEq, sigmaEq, ?_⟩
  rw [hsig_S, hM_n]; omega


def okTR (t r z : ℕ) : Bool :=
  [0, 1, 3, 4, 5, 6, 7, 8, 9].any fun d =>
    decide (d * r ≤ z) &&
      let y := z - d * r
      let q := y / t
      let rem := y % t
      (ok315 q && ok315 rem) || (decide (1 ≤ q) && ok315 (q - 1) && ok315 (rem + t))

def badTR (t r z : ℕ) : Bool :=
  decide (z < 3 * t + 9 * r) && !(okTR t r z)

def repTrp (z t r p : ℕ) : Bool :=
  [1, 3, 4, 5, 6, 7, 8, 9].any fun c =>
    decide (c * p ≤ z) &&
      let rem := z - c * p
      ok315 rem || (decide (t ≤ rem) && ok315 (rem - t)) ||
      (decide (r ≤ rem) && ok315 (rem - r)) || (decide (t + r ≤ rem) && ok315 (rem - t - r))

def walkGcdRep (z t0 r0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, minRem, q, m, s =>
    Nat.ble (10^21) m || Nat.ble (2 * m) s || !(Nat.beq (z % Nat.gcd s (2 * m)) 0) ||
    (let d := 2 * m - s
     let a := s / d + 1
     let lo := max q a
     let cand := (s - z) / d
     (Nat.blt 1 minRem || !(Nat.beq ((s - z) % d) 0) || Nat.blt cand q ||
      Nat.ble (10^21) (m * cand) || repTrp z t0 r0 cand ||
      !(Nat.beq (z % Nat.gcd (s * (cand + 1)) (2 * m * cand)) 0)) &&
     testRange lo (ceiling m (a + 1) (k + 1)) fun t =>
       !(rough t) || repTrp z t0 r0 t ||
       powers t ((10^21 - 1) / t + 1) m s (walkGcdRep z t0 r0 k (minRem - 1) (t + 2)))

def walkGcdStep (z t0 r0 k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || repTrp z t0 r0 t ||
  powers t ((10^21 - 1) / t + 1) m s (walkGcdRep z t0 r0 k (minRem - 1) (t + 2))

theorem walkGcd_from_testOdd {z t0 r0 k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s - z) % (2 * m - s)) 0) || Nat.blt ((s - z) / (2 * m - s)) q ||
      Nat.ble (10^21) (m * ((s - z) / (2 * m - s))) || repTrp z t0 r0 ((s - z) / (2 * m - s)) ||
      !(Nat.beq (z % Nat.gcd (s * ((s - z) / (2 * m - s) + 1)) (2 * m * ((s - z) / (2 * m - s)))) 0)) = true)
    (hst : (if Nat.beq ((max q (s / (2 * m - s) + 1)) % 2) 1 then max q (s / (2 * m - s) + 1) else max q (s / (2 * m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2 * m - s) + 1 + 1) (k + 1) - start + 1) / 2) = count)
    (hodd : testOdd (walkGcdStep z t0 r0 k minRem m s) count start = true) :
    walkGcdRep z t0 r0 (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s / (2 * m - s) + 1)) (ceiling m (s / (2 * m - s) + 1 + 1) (k + 1))
      (fun t => !(rough t) || repTrp z t0 r0 t ||
        powers t ((10^21 - 1) / t + 1) m s (walkGcdRep z t0 r0 k (minRem - 1) (t + 2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold walkGcdRep; dsimp only; rw [hhead, hr]; simp

def testStep12 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, z => f z && testStep12 f k (z + 12)

theorem testStep12_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testStep12 f a s = true) (h2 : testStep12 f b (s + 12 * a) = true) :
    testStep12 f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testStep12] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testStep12]
    rw [testStep12, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 12 + 12 * a = s + 12 * (a + 1) by omega] using h2)⟩

theorem testStep12_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 12 * a = s2)
    (h1 : testStep12 f a s = true) (h2 : testStep12 f b s2 = true) :
    testStep12 f c s = true := by
  subst hc; subst hs; exact testStep12_split h1 h2

theorem testStep12_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testStep12 f 1 s = true := by
  simp [testStep12, h]

theorem testStep12_sound {f : ℕ → Bool} {k s z : ℕ} (ok : testStep12 f k s = true)
    (hs : s % 12 = 6) (hz : z % 12 = 6) (lb : s ≤ z) (ub : z < s + 12 * k) : f z = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testStep12, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le lb with rfl | hgt
    · exact ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

def checkBadZ (t r z : ℕ) : Bool :=
  okTR t r z || powers t 1000000000000000000000 315 624 (fun m s => powers r 1000000000000000000000 m s (walkGcdRep z t r 5 2 (r + 2)))

def checkHiR (t r : ℕ) : Bool :=
  !(rough r) || testStep12 (checkBadZ t r) ((3 * t + 9 * r + 5) / 12) 6

def checkHiT (t hiR : ℕ) : Bool :=
  testRange (t + 2) hiR (checkHiR t)

theorem checkHiT_from_testOdd {t hiR count start : ℕ}
    (hst : (if Nat.beq ((t + 2) % 2) 1 then t + 2 else t + 2 + 1) = start)
    (hcnt : ((hiR - start + 1) / 2) = count)
    (hodd : testOdd (checkHiR t) count start = true) :
    checkHiT t hiR = true := by
  unfold checkHiT testRange; dsimp only; rw [hst, hcnt]; exact hodd

def testRangeAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => f x && testRangeAll f k (x + 1)

theorem testRangeAll_sound {f : ℕ → Bool} {k s x : ℕ} (ok : testRangeAll f k s = true)
    (lb : s ≤ x) (ub : x < s + k) : f x = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testRangeAll, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le lb with rfl | hgt
    · exact ok.1
    · exact ih ok.2 (by omega) (by omega)

def scanW_t313_r631_z630 (m s : ℕ) : Bool := powers 631 1000000000000000000000 m s (walkGcdRep 630 313 631 5 2 633)
def scanW_t313_r641_z630 (m s : ℕ) : Bool := powers 641 1000000000000000000000 m s (walkGcdRep 630 313 641 5 2 643)
def scanW_t313_r643_z630 (m s : ℕ) : Bool := powers 643 1000000000000000000000 m s (walkGcdRep 630 313 643 5 2 645)
def scanW_t313_r647_z630 (m s : ℕ) : Bool := powers 647 1000000000000000000000 m s (walkGcdRep 630 313 647 5 2 649)
def scanW_t313_r653_z630 (m s : ℕ) : Bool := powers 653 1000000000000000000000 m s (walkGcdRep 630 313 653 5 2 655)
def scanW_t313_r659_z630 (m s : ℕ) : Bool := powers 659 1000000000000000000000 m s (walkGcdRep 630 313 659 5 2 661)
def scanW_t313_r661_z630 (m s : ℕ) : Bool := powers 661 1000000000000000000000 m s (walkGcdRep 630 313 661 5 2 663)
def scanW_t313_r673_z630 (m s : ℕ) : Bool := powers 673 1000000000000000000000 m s (walkGcdRep 630 313 673 5 2 675)
def scanW_t313_r677_z630 (m s : ℕ) : Bool := powers 677 1000000000000000000000 m s (walkGcdRep 630 313 677 5 2 679)
def scanW_t313_r683_z630 (m s : ℕ) : Bool := powers 683 1000000000000000000000 m s (walkGcdRep 630 313 683 5 2 685)
def scanW_t313_r691_z630 (m s : ℕ) : Bool := powers 691 1000000000000000000000 m s (walkGcdRep 630 313 691 5 2 693)
def scanW_t313_r701_z630 (m s : ℕ) : Bool := powers 701 1000000000000000000000 m s (walkGcdRep 630 313 701 5 2 703)
def scanW_t313_r709_z630 (m s : ℕ) : Bool := powers 709 1000000000000000000000 m s (walkGcdRep 630 313 709 5 2 711)

theorem powerSum_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum_succ_mul, add_mul, one_mul, pow_succ]
    have h1 : p * powerSum p e * (p - 1) = p * (powerSum p e * (p - 1)) := by ring
    have h2 : p * (powerSum p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have : powerSum p e * (p - 1) + 1 ≤ p * p ^ e := ih
      nlinarith
    have h3 : p * (p * p ^ e) = p * (p ^ e * p) := by ring
    omega

theorem powerSum_ratio_le {p k B : ℕ} (hB : 2 ≤ B) (hBp : B ≤ p) (hp : p.Prime) :
    powerSum p k * (B - 1) ≤ p ^ k * B := by
  have hlt := powerSum_mul_pred_lt hp.two_le k
  have hcross : (B - 1) * p ≤ B * (p - 1) := by
    have h1 : B * (p - 1) + B = B * p := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right B (by omega))
    have h2 : (B - 1) * p + p = B * p := by
      rw [Nat.mul_sub_right_distrib, one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left p (by omega))
    omega
  have hmul4 : powerSum p k * (B - 1) * p ≤ p ^ k * B * p :=
    calc powerSum p k * (B - 1) * p
        = powerSum p k * ((B - 1) * p) := by ring
      _ ≤ powerSum p k * (B * (p - 1)) := Nat.mul_le_mul_left _ hcross
      _ = B * (powerSum p k * (p - 1)) := by ring
      _ ≤ B * (p * p ^ k) := Nat.mul_le_mul_left B hlt.le
      _ = p ^ k * B * p := by ring
  exact Nat.le_of_mul_le_mul_right hmul4 hp.pos

theorem tailFits_mono {a b : ℕ} {xs : Coordinates} (hab : a ≤ b) (h : TailFits b xs) : TailFits a xs := by
  cases xs with
  | nil => trivial
  | cons x rest => exact ⟨hab.trans h.1, h.2⟩

theorem tail_ratio_bound {B : ℕ} (hB : 2 ≤ B) {xs : Coordinates} (fit : TailFits B xs) :
    divisorSum xs * (B - 1) ^ xs.length ≤ number xs * B ^ xs.length := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hBq, _, hqp, _, _, tl⟩ := fit
    have hq2 : 2 ≤ q := hqp.two_le
    have hstep : powerSum q e * (B - 1) ≤ q ^ e * B := by
      have hlt := powerSum_mul_pred_lt hq2 e
      have hcross : (B - 1) * q ≤ B * (q - 1) := by
        have h1 : B * (q - 1) + B = B * q := by
          rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right B (by omega))
        have h2 : (B - 1) * q + q = B * q := by
          rw [Nat.mul_sub_right_distrib, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left q (by omega))
        omega
      have hmul : powerSum q e * ((B - 1) * q) ≤ powerSum q e * (B * (q - 1)) := Nat.mul_le_mul_left _ hcross
      have hmul2 : powerSum q e * (B * (q - 1)) = B * (powerSum q e * (q - 1)) := by ring
      have hmul3 : B * (powerSum q e * (q - 1)) ≤ B * (q * q ^ e) := Nat.mul_le_mul_left B hlt.le
      have hmul4 : powerSum q e * (B - 1) * q ≤ q ^ e * B * q := by nlinarith
      exact Nat.le_of_mul_le_mul_right hmul4 (by omega)
    have htl := ih (tailFits_mono (by omega : B ≤ q + 2) tl)
    have hds : divisorSum ((q, e) :: xs) = powerSum q e * divisorSum xs := rfl
    rw [hds, number_cons, List.length_cons, pow_succ, pow_succ]
    calc powerSum q e * divisorSum xs * ((B - 1) ^ xs.length * (B - 1))
        = (powerSum q e * (B - 1)) * (divisorSum xs * (B - 1) ^ xs.length) := by ring
      _ ≤ (q ^ e * B) * (number xs * B ^ xs.length) := Nat.mul_le_mul hstep htl
      _ = q ^ e * number xs * (B ^ xs.length * B) := by ring

def CoversP (bad : ℕ → Bool) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → bad z = false → ∃ T ⊆ A, ∑ x ∈ T, x = z

def ScaledP (bad : ℕ → Bool) (m : ℕ) : Prop :=
  ∃ n : ℕ, 2 * m ≤ 3 * n ∧ CoversP bad m.properDivisors n

def ReserveP (bad : ℕ → Bool) (B p : ℕ) : Prop :=
  ∀ z : ℕ, 2 * B < 3 * z →
    ∃ v : ℕ, v ≤ z / p ∧ bad (z / p - v) = false ∧
      ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ x ∈ T, x = z % p + v * p

private theorem liftP {bad : ℕ → Bool} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : ScaledP bad A) (hp : p.Prime) (reserve : ReserveP bad B p) : ScaledP bad (A * p) := by
  obtain ⟨n, le, hc⟩ := sc
  have pp := hp.pos
  refine ⟨n * p, by rw [← mul_assoc 2, ← mul_assoc 3]; exact Nat.mul_le_mul_right _ le, ?_⟩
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

private theorem lift_powersP {bad : ℕ → Bool} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : ScaledP bad A) (hp : p.Prime) (reserve : ReserveP bad B p) (e : ℕ) : ScaledP bad (A * p ^ e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact liftP (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

private theorem large_reserveP {bad : ℕ → Bool} {g v_lo r_len mult p B : ℕ}
    (sc : ScaledP bad B) (hgb : ∀ z, bad z = true → z ≤ g)
    (hnr : ∀ y, r_len ≤ y → ∃ j ≤ r_len, bad (y - j) = false)
    (hp : p.Prime) (hvlo : g < v_lo * p) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (size : mult * p ≤ B) (nd : ¬ p ∣ B) : ReserveP bad B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hnp : (v_lo + r_len + 1) * p ≤ n := by nlinarith
  have hzp : (v_lo + r_len + 1) * p < z := by nlinarith
  have hdiv : v_lo + r_len + 1 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr hzp.le
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  let y := z / p - v_lo
  have hy_ge : r_len ≤ y := by dsimp only [y]; omega
  obtain ⟨j, hj_le, hyj_ng⟩ := hnr y hy_ge
  have hv_le : v_lo + j ≤ z / p := by omega
  have hsub_eq : z / p - (v_lo + j) = y - j := by dsimp only [y]; omega
  have hs_ng : bad (z % p + (v_lo + j) * p) = false := by
    cases hb : bad (z % p + (v_lo + j) * p)
    · rfl
    · have := hgb _ hb
      have : v_lo * p ≤ (v_lo + j) * p := Nat.mul_le_mul_right p (Nat.le_add_right v_lo j)
      omega
  have hs_le : z % p + (v_lo + j) * p ≤ n := by
    have : (v_lo + j) * p + p ≤ (v_lo + r_len + 1) * p := by
      have h1 : v_lo + j + 1 ≤ v_lo + r_len + 1 := by omega
      calc (v_lo + j) * p + p = (v_lo + j + 1) * p := by ring
        _ ≤ (v_lo + r_len + 1) * p := Nat.mul_le_mul_right p h1
    omega
  obtain ⟨T, hT, eT⟩ := cov (z % p + (v_lo + j) * p) hs_le hs_ng
  exact ⟨v_lo + j, hv_le, hsub_eq ▸ hyj_ng, T, hT, hnd T hT, eT⟩

private theorem not_dvd_315 {p : ℕ} (hp : p.Prime) (hlo : 311 ≤ p) : ¬ p ∣ 315 := by
  intro h
  have hle : p ≤ 315 := Nat.le_of_dvd (by decide) h
  have hchk : ∀ x ≤ 315, 311 ≤ x → x.Prime → ¬ x ∣ 315 := by decide +kernel
  exact hchk p hle hlo hp h

private theorem rep_315tr {t r a c d w : ℕ}
    (ht_lo : 311 ≤ t) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (ha : ok315 a = true) (hc : ok315 c = true) (hd : ok315 d = true) (hw : ok315p w = true) :
    ∃ T ⊆ (315 * t * r).properDivisors, ∑ x ∈ T, x = a + c * t + d * r + w * (t * r) := by
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨C, hC, eC⟩ := ok315_sound hc
  obtain ⟨D, hD, eD⟩ := ok315_sound hd
  obtain ⟨W, hW, eW⟩ := ok315p_sound hw
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have htr_pos : 0 < t * r := Nat.mul_pos ht_pos hr_pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have ht_ndr : ¬ t ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq ht_pr hr_pr).mp h; omega
  have hr_ndt : ¬ r ∣ t := fun h => by have := (Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp h; omega
  let S1 := A
  let S2 := C.image (· * t)
  let S3 := D.image (· * r)
  let S4 := W.image (· * (t * r))
  have hS1_nt : ∀ x ∈ S1, ¬ t ∣ x := fun x hx h => ht_nd315 (h.trans (Nat.mem_divisors.mp (hA hx)).1)
  have hS1_nr : ∀ x ∈ S1, ¬ r ∣ x := fun x hx h => hr_nd315 (h.trans (Nat.mem_divisors.mp (hA hx)).1)
  have hS2_t : ∀ x ∈ S2, t ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_left t u
  have hS2_nr : ∀ x ∈ S2, ¬ r ∣ x := fun x hx h => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rcases hr_pr.dvd_mul.mp h with hu' | ht'
    · exact hr_nd315 (hu'.trans (Nat.mem_divisors.mp (hC hu)).1)
    · exact hr_ndt ht'
  have hS3_nt : ∀ x ∈ S3, ¬ t ∣ x := fun x hx h => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rcases ht_pr.dvd_mul.mp h with hu' | hr'
    · exact ht_nd315 (hu'.trans (Nat.mem_divisors.mp (hD hu)).1)
    · exact ht_ndr hr'
  have hS3_r : ∀ x ∈ S3, r ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_left r u
  have hS4_t : ∀ x ∈ S4, t ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_of_dvd_right (dvd_mul_right t r) u
  have hS4_r : ∀ x ∈ S4, r ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_of_dvd_right (dvd_mul_left r t) u
  have d12 : Disjoint S1 S2 := disjoint_left.mpr fun x h1 h2 => hS1_nt x h1 (hS2_t x h2)
  have d12_3 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun x h12 h3 => by
    rcases mem_union.mp h12 with h1 | h2
    · exact hS1_nr x h1 (hS3_r x h3)
    · exact hS2_nr x h2 (hS3_r x h3)
  have d123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_left.mpr fun x h123 h4 => by
    rcases mem_union.mp h123 with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact hS1_nt x h1 (hS4_t x h4)
      · exact hS2_nr x h2 (hS4_r x h4)
    · exact hS3_nt x h3 (hS4_t x h4)
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4, union_subset (union_subset (union_subset ?_ ?_) ?_) ?_, ?_⟩
  · intro x hx
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hC hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hD hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    have hdvd : u * r ∣ 315 * t * r := by
      have : 315 * t * r = (315 * r) * t := by ring
      rw [this]; exact dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 r) t
    exact Nat.mem_properDivisors.mpr ⟨hdvd, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hu315, hult⟩ := Nat.mem_properDivisors.mp (hW hu)
    have hdvd : u * (t * r) ∣ 315 * t * r := by rw [mul_assoc 315]; exact mul_dvd_mul_right hu315 (t * r)
    exact Nat.mem_properDivisors.mpr ⟨hdvd, by rw [mul_assoc 315]; exact Nat.mul_lt_mul_of_pos_right hult htr_pos⟩
  · rw [sum_union d123_4, sum_union d12_3, sum_union d12,
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right ht_pos e),
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hr_pos e),
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right htr_pos e),
      ← sum_mul, ← sum_mul, ← sum_mul, eA, eC, eD, eW]

private theorem pigeonhole_mod_t {t r y : ℕ} {S : Finset ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hcard : 9 ≤ S.card) (hspan : ∀ d1 ∈ S, ∀ d2 ∈ S, d1 ≤ d2 → d2 - d1 < t)
    (hle : ∀ d ∈ S, d * r ≤ y) :
    ∃ d ∈ S, ok315 ((y - d * r) % t) = true := by
  have ht_pos : 0 < t := ht_pr.pos
  have ht_ndr : ¬ t ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq ht_pr hr_pr).mp h; omega
  let f : ℕ → ℕ := fun d => (y - d * r) % t
  have hinj : Set.InjOn f S := by
    intro d1 hd1 d2 hd2 heq
    have hsub : ∀ a b, a ∈ S → b ∈ S → a ≤ b → f a = f b → a = b := by
      intro a b ha hb hab hfeq
      have h1 : b * r ≤ y := hle b hb
      have h2 : a * r ≤ b * r := Nat.mul_le_mul_right r hab
      have hdiff : (y - a * r) - (y - b * r) = (b - a) * r := by
        rw [Nat.sub_mul]; omega
      have htdvd : t ∣ (b - a) * r := by
        have hm1 := Nat.mod_add_div (y - a * r) t
        have hm2 := Nat.mod_add_div (y - b * r) t
        have hfeq' : (y - a * r) % t = (y - b * r) % t := hfeq
        refine ⟨(y - a * r) / t - (y - b * r) / t, ?_⟩
        have hqle : (y - b * r) / t ≤ (y - a * r) / t := Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]; omega
      rcases ht_pr.dvd_mul.mp htdvd with hba | hr'
      · by_cases h0 : b - a = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hba
          have := hspan a ha b hb hab; omega
      · exact absurd hr' ht_ndr
    rcases le_total d1 d2 with h | h
    · exact hsub d1 d2 hd1 hd2 h heq
    · exact (hsub d2 d1 hd2 hd1 h heq.symm).symm
  let bad8 : Finset ℕ := {2, 307, 310, 311, 312, 313, 314, 317}
  have hbad8_card : bad8.card ≤ 8 := by decide
  by_contra! hall
  have hsub : S.image f ⊆ bad8 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have hlt : f d < t := Nat.mod_lt _ ht_pos
    have hfalse : ok315 (f d) = false := by
      cases h : ok315 (f d)
      · rfl
      · exact absurd h (hall d hd)
    unfold ok315 at hfalse
    simp only [decide_eq_false_iff_not] at hfalse
    simp only [bad8, mem_insert, mem_singleton]; omega
  have hc1 : (S.image f).card = S.card := card_image_of_injOn hinj
  have hc2 : (S.image f).card ≤ bad8.card := card_le_card hsub
  omega

private theorem pigeonhole_mod_r {t r y : ℕ}
    (ht_lo : 311 ≤ t) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hle : 190 * t ≤ y) :
    ∃ c ∈ Icc 3 190, ok315 ((y - c * t) % r) = true := by
  have hr_pos : 0 < r := hr_pr.pos
  have hr_ndt : ¬ r ∣ t := fun h => by have := (Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp h; omega
  let S : Finset ℕ := Icc 3 190
  let f : ℕ → ℕ := fun c => (y - c * t) % r
  have hinj : Set.InjOn f S := by
    intro c1 hc1 c2 hc2 heq
    have hsub : ∀ a b, a ∈ S → b ∈ S → a ≤ b → f a = f b → a = b := by
      intro a b ha hb hab hfeq
      have ha' := mem_Icc.mp ha
      have hb' := mem_Icc.mp hb
      have h1 : b * t ≤ y := (Nat.mul_le_mul_right t hb'.2).trans hle
      have h2 : a * t ≤ b * t := Nat.mul_le_mul_right t hab
      have hdiff : (y - a * t) - (y - b * t) = (b - a) * t := by rw [Nat.sub_mul]; omega
      have hrdvd : r ∣ (b - a) * t := by
        have hm1 := Nat.mod_add_div (y - a * t) r
        have hm2 := Nat.mod_add_div (y - b * t) r
        have hfeq' : (y - a * t) % r = (y - b * t) % r := hfeq
        refine ⟨(y - a * t) / r - (y - b * t) / r, ?_⟩
        have hqle : (y - b * t) / r ≤ (y - a * t) / r := Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]; omega
      rcases hr_pr.dvd_mul.mp hrdvd with hba | ht'
      · by_cases h0 : b - a = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hba; omega
      · exact absurd ht' hr_ndt
    rcases le_total c1 c2 with h | h
    · exact hsub c1 c2 hc1 hc2 h heq
    · exact (hsub c2 c1 hc2 hc1 h heq.symm).symm
  let bad9 : Finset ℕ := {2, 307, 310, 311, 312, 313, 314, 317, 622}
  let badTop : Finset ℕ := Icc 625 794
  have hcard_bad : (bad9 ∪ badTop).card ≤ 179 := by
    have h1 : (bad9 ∪ badTop).card ≤ bad9.card + badTop.card := card_union_le bad9 badTop
    have h2 : bad9.card ≤ 9 := by decide
    have h3 : badTop.card = 170 := by simp [badTop]
    omega
  by_contra! hall
  have hsub : S.image f ⊆ bad9 ∪ badTop := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    have hlt : f c < r := Nat.mod_lt _ hr_pos
    have hfalse : ok315 (f c) = false := by
      cases h : ok315 (f c)
      · rfl
      · exact absurd h (hall c hc)
    unfold ok315 at hfalse
    simp only [decide_eq_false_iff_not] at hfalse
    rw [mem_union]
    by_cases hle624 : f c ≤ 624
    · left; simp only [bad9, mem_insert, mem_singleton]; omega
    · right; rw [mem_Icc]; omega
  have hc1 : (S.image f).card = 188 := by rw [card_image_of_injOn hinj]; simp [S]
  have hc2 : (S.image f).card ≤ (bad9 ∪ badTop).card := card_le_card hsub
  omega

private theorem rep3_range {t r y : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hlo : 3 * t + 9 * r ≤ y) (hhi : y ≤ 615 * r + 621 * t) :
    ∃ a c d, ok315 a = true ∧ ok315 c = true ∧ ok315 d = true ∧ a + c * t + d * r = y := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have go_Icc : ∀ d0 : ℕ, 3 ≤ d0 → d0 + 8 ≤ 621 → (d0 + 8 < 307 ∨ 318 ≤ d0) →
      (d0 + 8) * r + 3 * t ≤ y →
      ((y ≤ d0 * r + 306 * t) ∨ (d0 * r + 318 * t + 8 * r ≤ y ∧ y ≤ d0 * r + 621 * t)) →
      ∃ a c d, ok315 a = true ∧ ok315 c = true ∧ ok315 d = true ∧ a + c * t + d * r = y := by
    intro d0 hd0_lo hd0_hi hd0_gap hylo hyhi
    have hcard : 9 ≤ (Icc d0 (d0 + 8)).card := by simp; omega
    obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := y) ht_lo ht_hi ht_pr hr_pr htr hcard
      (fun d1 h1 d2 h2 h12 => by rw [mem_Icc] at h1 h2; omega)
      (fun d hd => by rw [mem_Icc] at hd; have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd.2; omega)
    rw [mem_Icc] at hd_mem
    have hdr_le : d * r ≤ y := by have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd_mem.2; omega
    have hdr_ge : d0 * r ≤ d * r := Nat.mul_le_mul_right r hd_mem.1
    have hd_ok : ok315 d = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
    let q := (y - d * r) / t
    let a := (y - d * r) % t
    have hdiv : a + q * t = y - d * r := by dsimp only [a, q]; rw [mul_comm ((y - d * r) / t) t]; exact Nat.mod_add_div _ t
    have hq_ok : ok315 q = true := by
      rcases hyhi with hlow | ⟨hmid_lo, hmid_hi⟩
      · have hq_lo : 3 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by
          have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd_mem.2; omega)
        have hq_hi : q ≤ 306 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
        unfold ok315; simp only [decide_eq_true_eq]; omega
      · have hq_lo : 318 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by
          have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd_mem.2
          have : (d0 + 8) * r = d0 * r + 8 * r := by ring
          omega)
        have hq_hi : q ≤ 621 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
        unfold ok315; simp only [decide_eq_true_eq]; omega
    exact ⟨a, q, d, ha, hq_ok, hd_ok, by omega⟩
  by_cases h1 : y ≤ 306 * t
  · let S0 : Finset ℕ := {0, 1, 3, 4, 5, 6, 7, 8, 9}
    obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := y) ht_lo ht_hi ht_pr hr_pr htr (by decide : 9 ≤ S0.card)
      (fun d1 h1 d2 h2 h12 => by simp only [S0, mem_insert, mem_singleton] at h1 h2; omega)
      (fun d hd => by
        have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd; omega
        have : d * r ≤ 9 * r := Nat.mul_le_mul_right r hd9; omega)
    have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd_mem; omega
    have hd_ok : ok315 d = true := by simp only [S0, mem_insert, mem_singleton] at hd_mem; unfold ok315; simp only [decide_eq_true_eq]; omega
    have hdr_le : d * r ≤ 9 * r := Nat.mul_le_mul_right r hd9
    let q := (y - d * r) / t
    let a := (y - d * r) % t
    have hdiv : a + q * t = y - d * r := by dsimp only [a, q]; rw [mul_comm ((y - d * r) / t) t]; exact Nat.mod_add_div _ t
    have hq_lo : 3 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by omega)
    have hq_hi : q ≤ 306 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
    have hq_ok : ok315 q = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
    exact ⟨a, q, d, ha, hq_ok, hd_ok, by omega⟩
  · by_cases h2 : y ≤ 298 * r + 306 * t
    · let d0 := max 3 ((y - 306 * t + r - 1) / r)
      have hd0_lo : 3 ≤ d0 := le_max_left _ _
      have hd0_hi : d0 ≤ 298 := by
        dsimp only [d0]; apply max_le (by decide)
        exact (Nat.div_le_iff_le_mul_add_pred hr_pos).mpr (by omega)
      have hceil : y ≤ d0 * r + 306 * t := by
        have hd_ge : (y - 306 * t + r - 1) / r ≤ d0 := le_max_right _ _
        have hdm := Nat.mod_add_div (y - 306 * t + r - 1) r
        rw [mul_comm r] at hdm
        have hrm := Nat.mod_lt (y - 306 * t + r - 1) hr_pos
        have : y - 306 * t ≤ ((y - 306 * t + r - 1) / r) * r := by omega
        have : ((y - 306 * t + r - 1) / r) * r ≤ d0 * r := Nat.mul_le_mul_right r hd_ge
        omega
      have hylo : (d0 + 8) * r + 3 * t ≤ y := by
        dsimp only [d0]
        by_cases hm : (y - 306 * t + r - 1) / r ≤ 3
        · rw [max_eq_left hm]; omega
        · rw [max_eq_right (by omega : 3 ≤ (y - 306 * t + r - 1) / r), add_mul]
          have hmul : ((y - 306 * t + r - 1) / r) * r ≤ y - 306 * t + r - 1 := Nat.div_mul_le_self _ r
          omega
      exact go_Icc d0 hd0_lo (by omega) (Or.inl (by omega)) hylo (Or.inl hceil)
    · by_cases h3 : y ≤ 610 * r + 306 * t
      · let d0 := max 318 ((y - 306 * t + r - 1) / r)
        have hd0_lo : 318 ≤ d0 := le_max_left _ _
        have hd0_hi : d0 ≤ 610 := by
          dsimp only [d0]; apply max_le (by decide)
          exact (Nat.div_le_iff_le_mul_add_pred hr_pos).mpr (by omega)
        have hceil : y ≤ d0 * r + 306 * t := by
          have hd_ge : (y - 306 * t + r - 1) / r ≤ d0 := le_max_right _ _
          have hdm := Nat.mod_add_div (y - 306 * t + r - 1) r
          rw [mul_comm r] at hdm
          have hrm := Nat.mod_lt (y - 306 * t + r - 1) hr_pos
          have : y - 306 * t ≤ ((y - 306 * t + r - 1) / r) * r := by omega
          have : ((y - 306 * t + r - 1) / r) * r ≤ d0 * r := Nat.mul_le_mul_right r hd_ge
          omega
        have hylo : (d0 + 8) * r + 3 * t ≤ y := by
          dsimp only [d0]
          by_cases hm : (y - 306 * t + r - 1) / r ≤ 318
          · rw [max_eq_left hm]; omega
          · rw [max_eq_right (by omega : 318 ≤ (y - 306 * t + r - 1) / r), add_mul]
            have hmul : ((y - 306 * t + r - 1) / r) * r ≤ y - 306 * t + r - 1 := Nat.div_mul_le_self _ r
            omega
        exact go_Icc d0 (by omega) (by omega) (Or.inr hd0_lo) hylo (Or.inl hceil)
      · by_cases h4 : y ≤ 580 * r + 621 * t
        · exact go_Icc 580 (by decide) (by decide) (Or.inr (by decide)) (by omega) (Or.inr ⟨by omega, h4⟩)
        · let S1 : Finset ℕ := {615, 616, 617, 618, 619, 620, 621, 623, 624}
          obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := y) ht_lo ht_hi ht_pr hr_pr htr (by decide : 9 ≤ S1.card)
            (fun d1 h1 d2 h2 h12 => by simp only [S1, mem_insert, mem_singleton] at h1 h2; omega)
            (fun d hd => by
              have hd624 : d ≤ 624 := by simp only [S1, mem_insert, mem_singleton] at hd; omega
              have : d * r ≤ 624 * r := Nat.mul_le_mul_right r hd624; omega)
          have hd_lo : 615 ≤ d := by simp only [S1, mem_insert, mem_singleton] at hd_mem; omega
          have hd_hi : d ≤ 624 := by simp only [S1, mem_insert, mem_singleton] at hd_mem; omega
          have hd_ok : ok315 d = true := by simp only [S1, mem_insert, mem_singleton] at hd_mem; unfold ok315; simp only [decide_eq_true_eq]; omega
          have hdr_le : d * r ≤ 624 * r := Nat.mul_le_mul_right r hd_hi
          have hdr_ge : 615 * r ≤ d * r := Nat.mul_le_mul_right r hd_lo
          let q := (y - d * r) / t
          let a := (y - d * r) % t
          have hdiv : a + q * t = y - d * r := by dsimp only [a, q]; rw [mul_comm ((y - d * r) / t) t]; exact Nat.mod_add_div _ t
          have hq_lo : 318 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by omega)
          have hq_hi : q ≤ 621 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
          have hq_ok : ok315 q = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
          exact ⟨a, q, d, ha, hq_ok, hd_ok, by omega⟩

private theorem okTR_sound {t r z : ℕ}
    (ht_lo : 311 ≤ t) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hok : okTR t r z = true) :
    ∃ T ⊆ (315 * t * r).properDivisors, ∑ x ∈ T, x = z := by
  unfold okTR at hok
  obtain ⟨d, hd_mem, hd_ok⟩ := List.any_eq_true.mp hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd_ok
  obtain ⟨hdr, hbr⟩ := hd_ok
  have hd315 : ok315 d = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    unfold ok315; simp only [decide_eq_true_eq]; omega
  let y := z - d * r
  have hdiv : y % t + (y / t) * t = y := by rw [mul_comm]; exact Nat.mod_add_div y t
  rcases hbr with ⟨hq, hrem⟩ | ⟨⟨hq1, hqm⟩, hrem⟩
  · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hq hd315 (by decide : ok315p 0 = true)
    exact ⟨T, hT, by dsimp only [y] at hdiv; omega⟩
  · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hqm hd315 (by decide : ok315p 0 = true)
    have h1 : (y / t - 1) * t + t = (y / t) * t := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hq1)]
    exact ⟨T, hT, by dsimp only [y] at hdiv h1; omega⟩

private theorem scaledP_315tr {t r : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hcut : ∀ u < 3 * t + 9 * r, okTR t r u = false → 2 * (t * r) + u ≤ 615 * r + 621 * t) :
    ScaledP (badTR t r) (315 * t * r) := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have htr_pos : 0 < t * r := Nat.mul_pos ht_pos hr_pos
  have h2tr_le : 2 * (t * r) ≤ 615 * r + 621 * t := by
    have h2f : okTR t r 2 = false := by
      unfold okTR; rw [List.any_eq_false]
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and]
      intro hdr
      have hd0 : d = 0 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      subst hd0
      simp only [zero_mul, Nat.sub_zero, Nat.div_eq_of_lt (by omega : 2 < t), Nat.mod_eq_of_lt (by omega : 2 < t)]
      intro h; rcases h with ⟨_, h2⟩ | ⟨⟨h1, _⟩, _⟩
      · exact absurd h2 (by decide)
      · omega
    have := hcut 2 (by omega) h2f; omega
  refine ⟨210 * (t * r), le_of_eq (by ring), ?_⟩
  intro z hz hbad
  let w := z / (t * r)
  let u := z % (t * r)
  have hdiv : u + w * (t * r) = z := by dsimp only [w, u]; rw [mul_comm (z / (t * r)) (t * r)]; exact Nat.mod_add_div z (t * r)
  have hu_lt : u < t * r := Nat.mod_lt z htr_pos
  have hw_le : w ≤ 210 := (Nat.div_le_iff_le_mul_add_pred htr_pos).mpr (by omega)
  have finish : ∀ w' y, ok315p w' = true → 3 * t + 9 * r ≤ y → y ≤ 615 * r + 621 * t → y + w' * (t * r) = z →
      ∃ T ⊆ (315 * t * r).properDivisors, ∑ x ∈ T, x = z := by
    intro w' y hw' hylo hyhi heq
    obtain ⟨a, c, d, ha, hc, hd, hsum⟩ := rep3_range ht_lo ht_hi hr_hi ht_pr hr_pr htr hylo hyhi
    obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr ha hc hd hw'
    exact ⟨T, hT, by omega⟩
  by_cases hw0 : w = 0
  · have hzu : z = u := by rw [hw0, zero_mul, add_zero] at hdiv; exact hdiv.symm
    by_cases hlt : z < 3 * t + 9 * r
    · unfold badTR at hbad
      simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_false'] at hbad
      exact okTR_sound ht_lo ht_pr hr_pr htr hbad
    · exact finish 0 z (by decide) (by omega) (by nlinarith) (by omega)
  · by_cases hw2 : w = 2
    · exact finish 1 (u + t * r) (by decide) (by nlinarith) (by omega) (by rw [hw2] at hdiv; linarith)
    · by_cases hu_big : 3 * t + 9 * r ≤ u
      · have hw_ok : ok315p w = true := by unfold ok315p; simp only [decide_eq_true_eq]; omega
        exact finish w u hw_ok hu_big (by nlinarith) hdiv
      · by_cases hw3 : w = 3
        · have hz3 : u + 3 * (t * r) = z := by rw [hw3] at hdiv; exact hdiv
          by_cases huk : okTR t r u = true
          · unfold okTR at huk
            obtain ⟨d, hd_mem, hd_ok⟩ := List.any_eq_true.mp huk
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd_ok
            obtain ⟨hdr, hbr⟩ := hd_ok
            have hd315 : ok315 d = true := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
              unfold ok315; simp only [decide_eq_true_eq]; omega
            let yy := u - d * r
            have hdy : yy % t + (yy / t) * t = yy := by rw [mul_comm]; exact Nat.mod_add_div yy t
            rcases hbr with ⟨hq, hrem⟩ | ⟨⟨hq1, hqm⟩, hrem⟩
            · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hq hd315 (by decide : ok315p 3 = true)
              exact ⟨T, hT, by dsimp only [yy] at hdy; omega⟩
            · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hqm hd315 (by decide : ok315p 3 = true)
              have h1 : (yy / t - 1) * t + t = (yy / t) * t := by
                rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hq1)]
              exact ⟨T, hT, by dsimp only [yy] at hdy h1; omega⟩
          · have huf : okTR t r u = false := by cases h : okTR t r u; rfl; exact absurd h huk
            have hbound := hcut u (by omega) huf
            exact finish 1 (u + 2 * (t * r)) (by decide) (by nlinarith) (by nlinarith) (by linarith)
        · have hw1_ok : ok315p (w - 1) = true := by unfold ok315p; simp only [decide_eq_true_eq]; omega
          have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
          have heq : u + t * r + (w - 1) * (t * r) = z := by
            have h1 : (w - 1) * (t * r) + t * r = w * (t * r) := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (t * r) hw_pos)]
            omega
          exact finish (w - 1) (u + t * r) hw1_ok (by nlinarith) (by omega) heq

private theorem noRun_badTR {t r : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (htr : t < r) :
    ∀ y, 5 ≤ y → ∃ j ≤ 5, badTR t r (y - j) = false := by
  have hstep315 : ∀ x ≤ 613, ∃ j ≤ 5, j ≤ x ∧ ok315 (x - j) = true := by
    intro x hx
    by_cases h1 : ok315 x = true
    · exact ⟨0, by decide, by omega, by simpa using h1⟩
    · by_cases h2 : x = 2
      · exact ⟨1, by decide, by omega, by subst h2; decide⟩
      · by_cases h3 : x = 307
        · exact ⟨1, by decide, by omega, by subst h3; decide⟩
        · by_cases h4 : x = 317
          · exact ⟨1, by decide, by omega, by subst h4; decide⟩
          · have h310 : 310 ≤ x ∧ x ≤ 314 := by unfold ok315 at h1; simp only [decide_eq_true_eq] at h1; omega
            refine ⟨x - 309, by omega, by omega, ?_⟩
            rw [show x - (x - 309) = 309 by omega]; decide
  intro y hy5
  by_cases hbig : 3 * t + 9 * r ≤ y - 5
  · refine ⟨5, le_rfl, ?_⟩
    unfold badTR; simp only [show ¬ (y - 5 < 3 * t + 9 * r) by omega, decide_false, Bool.false_and]
  · have hylt : y < 3 * t + 9 * r + 5 := by omega
    have hmk : ∀ z, okTR t r z = true → badTR t r z = false := fun z hz => by unfold badTR; simp [hz]
    have hq_lt : y / t < 307 := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
    by_cases hq2 : y / t = 2
    · by_cases hyr : r + 5 ≤ y
      · let y1 := y - r
        have hy1_lt : y1 < 2 * t := by
          have hdm := Nat.mod_add_div y t; have hrm := Nat.mod_lt y (by omega : 0 < t); rw [hq2] at hdm; omega
        let rem1 := y1 % t
        obtain ⟨j, hj5, hjr, hok_rem⟩ := hstep315 rem1 (by have := Nat.mod_lt y1 (by omega : 0 < t); omega)
        refine ⟨j, hj5, hmk (y - j) ?_⟩
        unfold okTR; rw [List.any_eq_true]
        refine ⟨1, by decide, ?_⟩
        simp only [one_mul, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
        · have hsub : y - j - r = y1 - j := by omega
          rw [hsub]
          have hqeq : (y1 - j) / t = y1 / t := by
            have hdm := Nat.mod_add_div y1 t
            have : y1 - j = (rem1 - j) + t * (y1 / t) := by dsimp only [rem1] at *; omega
            rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < t), Nat.div_eq_of_lt (by have := Nat.mod_lt y1 (by omega : 0 < t); omega), zero_add]
          rw [hqeq]
          have hq1_le : y1 / t ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < t)).mpr (by omega)
          unfold ok315; simp only [decide_eq_true_eq]; omega
        · have hsub : y - j - r = y1 - j := by omega
          rw [hsub]
          have hmeq : (y1 - j) % t = rem1 - j := by
            have hdm := Nat.mod_add_div y1 t
            have : y1 - j = (rem1 - j) + t * (y1 / t) := by dsimp only [rem1] at *; omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt y1 (by omega : 0 < t); omega)]
          rwa [hmeq]
      · have hy_ge2t : 2 * t ≤ y := by
          have hdm := Nat.mod_add_div y t; rw [hq2] at hdm; omega
        have hy_lt : y - t ≤ 613 := by omega
        obtain ⟨j, hj5, hjx, hok_x⟩ := hstep315 (y - t) hy_lt
        refine ⟨j, hj5, hmk (y - j) ?_⟩
        unfold okTR; rw [List.any_eq_true]
        refine ⟨0, by decide, ?_⟩
        simp only [zero_mul, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hge2t : 2 * t ≤ y - j
        · right
          have hqeq : (y - j) / t = 2 := by
            have h1 : 2 ≤ (y - j) / t := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by omega)
            have h2 : (y - j) / t ≤ 2 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < t)).mpr (by
              have hdm := Nat.mod_add_div y t; have hrm := Nat.mod_lt y (by omega : 0 < t); rw [hq2] at hdm; omega)
            omega
          have hmeq : (y - j) % t + t = y - t - j := by
            have hdm := Nat.mod_add_div (y - j) t; rw [hqeq] at hdm; omega
          rw [hqeq, hmeq]
          exact ⟨⟨by decide, by decide⟩, hok_x⟩
        · left
          have hqeq : (y - j) / t = 1 := by
            have h1 : 1 ≤ (y - j) / t := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by omega)
            have h2 : (y - j) / t < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
            omega
          have hmeq : (y - j) % t = y - t - j := by
            have hdm := Nat.mod_add_div (y - j) t; rw [hqeq] at hdm; omega
          rw [hqeq, hmeq]
          exact ⟨by decide, hok_x⟩
    · let rem0 := y % t
      obtain ⟨j, hj5, hjr, hok_rem⟩ := hstep315 rem0 (by have := Nat.mod_lt y (by omega : 0 < t); omega)
      refine ⟨j, hj5, hmk (y - j) ?_⟩
      unfold okTR; rw [List.any_eq_true]
      refine ⟨0, by decide, ?_⟩
      simp only [zero_mul, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left
      have hdm := Nat.mod_add_div y t
      have hrem_lt : rem0 < t := Nat.mod_lt y (by omega : 0 < t)
      have hdecomp : y - j = (rem0 - j) + t * (y / t) := by dsimp only [rem0] at *; omega
      have hqeq : (y - j) / t = y / t := by
        rw [hdecomp, Nat.add_mul_div_left _ _ (by omega : 0 < t), Nat.div_eq_of_lt (by omega), zero_add]
      have hmeq : (y - j) % t = rem0 - j := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hqeq, hmeq]
      exact ⟨by unfold ok315; simp only [decide_eq_true_eq]; omega, hok_rem⟩

private theorem reserveP_t {t r : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r) :
    ReserveP (badTR t r) (315 * t * r) t := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have ht_ndr : ¬ t ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq ht_pr hr_pr).mp h; omega
  intro z hz
  let S0 : Finset ℕ := {0, 1, 3, 4, 5, 6, 7, 8, 9}
  let Y := z % t + 10 * t * r
  have h9r_Y : 9 * r ≤ Y := by
    dsimp only [Y]
    have h1 : 9 * r ≤ (10 * t) * r := Nat.mul_le_mul_right r (by omega)
    have h2 : (10 * t) * r = 10 * t * r := by ring
    omega
  obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := Y) ht_lo ht_hi ht_pr hr_pr htr (by decide : 9 ≤ S0.card)
    (fun d1 h1 d2 h2 h12 => by simp only [S0, mem_insert, mem_singleton] at h1 h2; omega)
    (fun d hd => by
      have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd; omega
      have : d * r ≤ 9 * r := Nat.mul_le_mul_right r hd9
      omega)
  have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd_mem; omega
  have hd_ok : ok315 d = true := by simp only [S0, mem_insert, mem_singleton] at hd_mem; unfold ok315; simp only [decide_eq_true_eq]; omega
  let a := (Y - d * r) % t
  have hmod_eq : (a + d * r) % t = z % t := by
    have h1 : d * r ≤ Y := (Nat.mul_le_mul_right r hd9).trans h9r_Y
    have h2 : (a + d * r) % t = (Y - d * r + d * r) % t := by
      dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, Nat.sub_add_cancel h1]
    dsimp only [Y]
    rw [show 10 * t * r = t * (10 * r) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]
  let v := (a + d * r) / t
  have hv_eq : z % t + v * t = a + d * r := by
    dsimp only [v]; rw [← hmod_eq, mul_comm ((a + d * r) / t) t]; exact Nat.mod_add_div (a + d * r) t
  have ha_lt : a < t := Nat.mod_lt _ ht_pos
  have hv_le26 : v ≤ 26 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by nlinarith)
  have hzp_ge : 210 * r ≤ z / t := (Nat.le_div_iff_mul_le ht_pos).mpr (by nlinarith)
  have hbad_f : badTR t r (z / t - v) = false := by
    unfold badTR; simp only [show ¬ (z / t - v < 3 * t + 9 * r) by omega, decide_false, Bool.false_and]
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨D, hD, eD⟩ := ok315_sound hd_ok
  have dis : Disjoint A (D.image (· * r)) := disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp h2
    have h1d := (Nat.mem_divisors.mp (hA h1)).1
    exact hr_nd315 ((dvd_mul_left r u).trans h1d)
  refine ⟨v, by omega, hbad_f, A ∪ D.image (· * r), union_subset ?_ ?_, ?_, ?_⟩
  · intro x hx
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hD hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    have hdvd : u * r ∣ 315 * t * r := by rw [show 315 * t * r = 315 * r * t by ring]; exact dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 r) t
    exact Nat.mem_properDivisors.mpr ⟨hdvd, by nlinarith⟩
  · intro x hx htx
    rcases mem_union.mp hx with h1 | h2
    · exact ht_nd315 (htx.trans (Nat.mem_divisors.mp (hA h1)).1)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      rcases ht_pr.dvd_mul.mp htx with htu | htr'
      · exact ht_nd315 (htu.trans (Nat.mem_divisors.mp (hD hu)).1)
      · exact ht_ndr htr'
  · rw [sum_union dis, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hr_pos e), ← sum_mul, eA, eD, hv_eq]

private theorem reserveP_r {t r : ℕ}
    (ht_lo : 311 ≤ t) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r) :
    ReserveP (badTR t r) (315 * t * r) r := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have hr_ndt : ¬ r ∣ t := fun h => by have := (Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp h; omega
  intro z hz
  let Y := z % r + 200 * r * t
  have h190t_Y : 190 * t ≤ Y := by
    dsimp only [Y]
    have h1 : 190 * t ≤ (200 * r) * t := Nat.mul_le_mul_right t (by omega)
    have h2 : (200 * r) * t = 200 * r * t := by ring
    omega
  obtain ⟨c, hc_mem, ha⟩ := pigeonhole_mod_r (y := Y) ht_lo hr_hi ht_pr hr_pr htr h190t_Y
  rw [mem_Icc] at hc_mem
  have hc_ok : ok315 c = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
  let a := (Y - c * t) % r
  have hmod_eq : (a + c * t) % r = z % r := by
    have h1 : c * t ≤ Y := (Nat.mul_le_mul_right t hc_mem.2).trans h190t_Y
    have h2 : (a + c * t) % r = (Y - c * t + c * t) % r := by
      dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, Nat.sub_add_cancel h1]
    dsimp only [Y]
    rw [show 200 * r * t = r * (200 * t) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]
  let v := (a + c * t) / r
  have hv_eq : z % r + v * r = a + c * t := by
    dsimp only [v]; rw [← hmod_eq, mul_comm ((a + c * t) / r) r]; exact Nat.mod_add_div (a + c * t) r
  have ha_lt : a < r := Nat.mod_lt _ hr_pos
  have hv_le191 : v ≤ 191 := (Nat.div_le_iff_le_mul_add_pred hr_pos).mpr (by nlinarith)
  have hzp_ge : 210 * t ≤ z / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by nlinarith)
  have hbad_f : badTR t r (z / r - v) = false := by
    unfold badTR; simp only [show ¬ (z / r - v < 3 * t + 9 * r) by omega, decide_false, Bool.false_and]
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨C, hC, eC⟩ := ok315_sound hc_ok
  have dis : Disjoint A (C.image (· * t)) := disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp h2
    have h1d := (Nat.mem_divisors.mp (hA h1)).1
    exact ht_nd315 ((dvd_mul_left t u).trans h1d)
  refine ⟨v, by omega, hbad_f, A ∪ C.image (· * t), union_subset ?_ ?_, ?_, ?_⟩
  · intro x hx
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hC hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 t) r, by nlinarith⟩
  · intro x hx hrx
    rcases mem_union.mp hx with h1 | h2
    · exact hr_nd315 (hrx.trans (Nat.mem_divisors.mp (hA h1)).1)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      rcases hr_pr.dvd_mul.mp hrx with hru | hrt'
      · exact hr_nd315 (hru.trans (Nat.mem_divisors.mp (hC hu)).1)
      · exact hr_ndt hrt'
  · rw [sum_union dis, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right ht_pos e), ← sum_mul, eA, eC, hv_eq]

private theorem repTrp_sound {n z t r p : ℕ}
    (hn_pos : 0 < n) (ht_lo : 311 ≤ t) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r) (hrp : r < p) (hp_pr : p.Prime)
    (hdvd : 315 * t * r * p ∣ n) (hrep : repTrp z t r p = true) :
    ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have hp_pos : 0 < p := hp_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have hp_gt315 : 315 < p := by
    obtain ⟨kt, _⟩ := ht_pr.odd_of_ne_two (by omega)
    obtain ⟨kr, _⟩ := hr_pr.odd_of_ne_two (by omega)
    obtain ⟨kp, _⟩ := hp_pr.odd_of_ne_two (by omega)
    have : p ≠ 315 := fun h => by subst h; exact absurd hp_pr (by norm_num)
    omega
  have hn_ge : 315 * t * r * p ≤ n := Nat.le_of_dvd hn_pos hdvd
  have h315_dvd : 315 ∣ n := (dvd_mul_right 315 t).trans ((dvd_mul_right (315 * t) r).trans ((dvd_mul_right (315 * t * r) p).trans hdvd))
  have ht_dvd : t ∣ n := (dvd_mul_left t 315).trans ((dvd_mul_right (315 * t) r).trans ((dvd_mul_right (315 * t * r) p).trans hdvd))
  have hr_dvd : r ∣ n := (dvd_mul_left r (315 * t)).trans ((dvd_mul_right (315 * t * r) p).trans hdvd)
  have h315p_dvd : 315 * p ∣ n := by
    have : 315 * t * r * p = (315 * p) * (t * r) := by ring
    rw [this] at hdvd; exact (dvd_mul_right (315 * p) (t * r)).trans hdvd
  unfold repTrp at hrep
  obtain ⟨c, hc_mem, hc_ok⟩ := List.any_eq_true.mp hrep
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc_ok
  obtain ⟨hcp, hbr⟩ := hc_ok
  have hc315 : ok315 c = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    unfold ok315; simp only [decide_eq_true_eq]; omega
  obtain ⟨C, hC, eC⟩ := ok315_sound hc315
  let Cp := C.image (· * p)
  have h315p_lt_n : 315 * p < n := by
    have htr1 : 1 < t * r := by nlinarith
    have h1 : 315 * p < 315 * t * r * p := by
      calc 315 * p = (315 * p) * 1 := by ring
        _ < (315 * p) * (t * r) := Nat.mul_lt_mul_of_pos_left htr1 (by positivity)
        _ = 315 * t * r * p := by ring
    exact h1.trans_le hn_ge
  have hCp_sub : Cp ⊆ n.properDivisors := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hC hu)).1
    have hule := Nat.le_of_dvd (by decide) hu315
    exact Nat.mem_properDivisors.mpr ⟨(mul_dvd_mul_right hu315 p).trans h315p_dvd, (Nat.mul_le_mul_right p hule).trans_lt h315p_lt_n⟩
  have hCp_gt : ∀ x ∈ Cp, r < x ∧ 315 < x := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hupos : 1 ≤ u := Nat.pos_of_mem_divisors (hC hu)
    exact ⟨by nlinarith, by nlinarith⟩
  have hCp_sum : ∑ x ∈ Cp, x = c * p := by
    rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp_pos e), ← sum_mul, eC]
  have mkA : ∀ a, ok315 a = true → ∃ A ⊆ n.properDivisors, (∀ x ∈ A, x ∣ 315 ∧ x ≤ 315) ∧ ∑ x ∈ A, x = a := fun a ha => by
    obtain ⟨A, hA, eA⟩ := ok315_sound ha
    refine ⟨A, fun x hx => ?_, fun x hx => ⟨(Nat.mem_divisors.mp (hA hx)).1, Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp (hA hx)).1⟩, eA⟩
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨hx315.trans h315_dvd, lt_of_le_of_lt (by omega : x ≤ 315 * p) h315p_lt_n⟩
  have ht_in : t ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨ht_dvd, lt_of_lt_of_le (by omega : t < 315 * p) h315p_lt_n.le⟩
  have hr_in : r ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hr_dvd, lt_of_lt_of_le (by omega : r < 315 * p) h315p_lt_n.le⟩
  let rem := z - c * p
  rcases hbr with ((ha | ⟨hle_t, ha⟩) | ⟨hle_r, ha⟩) | ⟨hle_tr, ha⟩
  · obtain ⟨A, hA, hAle, eA⟩ := mkA rem ha
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    exact ⟨A ∪ Cp, union_subset hA hCp_sub, by rw [sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega⟩
  · obtain ⟨A, hA, hAle, eA⟩ := mkA (rem - t) ha
    have ht_nA : t ∉ A := fun h => ht_nd315 (hAle t h).1
    have ht_nCp : t ∉ Cp := fun h => by have := (hCp_gt t h).1; omega
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    refine ⟨insert t (A ∪ Cp), insert_subset ht_in (union_subset hA hCp_sub), ?_⟩
    rw [sum_insert (fun h => by rcases mem_union.mp h with h | h; exact ht_nA h; exact ht_nCp h),
      sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega
  · obtain ⟨A, hA, hAle, eA⟩ := mkA (rem - r) ha
    have hr_nA : r ∉ A := fun h => hr_nd315 (hAle r h).1
    have hr_nCp : r ∉ Cp := fun h => by have := (hCp_gt r h).1; omega
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    refine ⟨insert r (A ∪ Cp), insert_subset hr_in (union_subset hA hCp_sub), ?_⟩
    rw [sum_insert (fun h => by rcases mem_union.mp h with h | h; exact hr_nA h; exact hr_nCp h),
      sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega
  · obtain ⟨A, hA, hAle, eA⟩ := mkA (rem - t - r) ha
    have ht_nA : t ∉ A := fun h => ht_nd315 (hAle t h).1
    have hr_nA : r ∉ A := fun h => hr_nd315 (hAle r h).1
    have ht_nCp : t ∉ Cp := fun h => by have := (hCp_gt t h).1; omega
    have hr_nCp : r ∉ Cp := fun h => by have := (hCp_gt r h).1; omega
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    refine ⟨insert t (insert r (A ∪ Cp)), insert_subset ht_in (insert_subset hr_in (union_subset hA hCp_sub)), ?_⟩
    rw [sum_insert (fun h => by
      rcases mem_insert.mp h with h | h
      · omega
      · rcases mem_union.mp h with h | h; exact ht_nA h; exact ht_nCp h),
      sum_insert (fun h => by rcases mem_union.mp h with h | h; exact hr_nA h; exact hr_nCp h),
      sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega

theorem walkGcdRep_sound {z t0 r0 k minRem b m s t e : ℕ} {xs : Coordinates}
    (ht0_lo : 311 ≤ t0) (ht0_pr : t0.Prime) (hr0_pr : r0.Prime) (ht0r0 : t0 < r0) (hr0_b : r0 < b)
    (h315tr_m : 315 * t0 * r0 ∣ m)
    (hnot : ¬ ∃ T ⊆ (m * number ((t, e) :: xs)).properDivisors, ∑ x ∈ T, x = z)
    (ok : walkGcdRep z t0 r0 k minRem b m s = true) (hmin : minRem ≤ xs.length + 1) (lb : 7 < b) (mp : 0 < m)
    (sz : z < s) (zp : 0 < z) (fit : TailFits b ((t, e) :: xs)) (rep : LastSingle ((t, e) :: xs))
    (fuel : xs.length + 1 ≤ k) (lt : m * number ((t, e) :: xs) < 10^21)
    (eq : s * divisorSum ((t, e) :: xs) = 2 * (m * number ((t, e) :: xs)) + z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs) := by omega
    have hn_pos : 0 < m * number ((t, e) :: xs) := Nat.mul_pos mp (tail_pos fit)
    have hgcd_z : Nat.gcd s (2 * m) ∣ z := by
      have hg1 : Nat.gcd s (2 * m) ∣ s * divisorSum ((t, e) :: xs) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left s (2 * m)) _
      have hg2 : Nat.gcd s (2 * m) ∣ 2 * (m * number ((t, e) :: xs)) := by
        rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * m)) _
      rw [eq] at hg1
      exact (Nat.dvd_add_right hg2).mp hg1
    have hgcd_mod : z % Nat.gcd s (2 * m) = 0 := Nat.mod_eq_zero_of_dvd hgcd_z
    have hm_lt : m < 10^21 := (Nat.le_mul_of_pos_right m (tail_pos fit)).trans_lt lt
    have h315tr_t_dvd : 315 * t0 * r0 * t ∣ m * number ((t, e) :: xs) := by
      rw [number_cons, ← mul_assoc]
      have hte : t ∣ t ^ e := dvd_pow_self t (by omega)
      exact dvd_mul_of_dvd_left (mul_dvd_mul h315tr_m hte) _
    simp only [walkGcdRep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq,
      Bool.eq_false_iff, ne_eq, Nat.beq_eq] at ok
    cases xs with
    | nil =>
      have ep1 : e = 1 := rep
      subst e
      simp only [divisorSum, number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, pow_one, powerSum, zero_add] at eq lt hnot hn_pos h315tr_t_dvd
      have df : s < 2 * m := by
        by_contra! bad
        nlinarith only [eq, sz, Nat.mul_le_mul_right t bad]
      have hok2 := (ok.resolve_left (by omega)).1
      have prod : s - z = t * (2 * m - s) := by
        have h := congrArg (fun x => t * x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s - z) / (2 * m - s) = t := by rw [prod, Nat.mul_div_cancel _ (by omega : 0 < 2 * m - s)]
      have rem : (s - z) % (2 * m - s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod, mul_comm]⟩
      have hgcd_fin : z % Nat.gcd (s * (t + 1)) (2 * m * t) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        have hg1 : Nat.gcd (s * (t + 1)) (2 * m * t) ∣ 2 * (m * t) + z := by
          have : s * (1 + t) = s * (t + 1) := by ring
          rw [← eq, this]; exact Nat.gcd_dvd_left _ _
        have hg2 : Nat.gcd (s * (t + 1)) (2 * m * t) ∣ 2 * (m * t) := by
          rw [← mul_assoc]; exact Nat.gcd_dvd_right _ _
        exact (Nat.dvd_add_right hg2).mp hg1
      simp only [List.length_nil] at hmin
      rw [div] at hok2
      rcases hok2 with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · omega
      · omega
      · omega
      · omega
      · exact hnot (repTrp_sound hn_pos ht0_lo ht0_pr hr0_pr ht0r0 (by omega) fit.2.2.1 h315tr_t_dvd h5)
      · omega
    | cons x xs =>
      obtain ⟨p, j⟩ := x
      obtain ⟨df, low⟩ : s < 2 * m ∧ s / (2 * m - s) + 1 ≤ t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r := ((p, j) :: xs).length + 1) rfl
      have hok_r := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow fuel us
      have ll : max b (s / (2 * m - s) + 1) ≤ t := max_le bt low
      have powlim : m * t ^ (xs.length + 1 + 1) < 10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have cup := ceiling_bound fuel tp powlim us.1
      have step_t := range_sound hok_r fit.2.2.2.1 ll cup
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at step_t
      have nt : ¬ rough t = false := by rw [rough_sound fit.2.2.1 (by omega)]; decide
      rcases step_t with (hbad_r | hrep_t) | hpow_t
      · exact nt hbad_r
      · exact hnot (repTrp_sound hn_pos ht0_lo ht0_pr hr0_pr ht0r0 (by omega) fit.2.2.1 h315tr_t_dvd hrep_t)
      · have hprod_lt : m * t ^ e * t < 10^21 := by
          have hpx : t ≤ number ((p, j) :: xs) := by
            rw [number_cons]
            have h1 : t ≤ p ^ j := (by have := tl.1; omega : t ≤ p).trans (Nat.le_self_pow (by have := tl.2.2.2.2.1; omega) p)
            exact h1.trans (Nat.le_mul_of_pos_right _ (tail_pos tl.2.2.2.2.2))
          have h1 : m * t ^ e * t ≤ m * number ((t, e) :: (p, j) :: xs) := by
            rw [number_cons, ← mul_assoc]; exact Nat.mul_le_mul_left _ hpx
          exact h1.trans_lt lt
        have hcap_t : m * t ^ e < (10^21 - 1) / t + 1 := by
          have h1 : m * t ^ e ≤ (10^21 - 1) / t := (Nat.le_div_iff_mul_le tp).mpr (by omega)
          omega
        have hsub_ok := powers_sound (by omega) ep mp (by
          have : (10^21 - 1) / t ≤ 10^21 - 1 := Nat.div_le_self _ _
          omega) hcap_t hpow_t
        have hne_sub : m * number ((t, e) :: (p, j) :: xs) = (m * t ^ e) * number ((p, j) :: xs) := by
          rw [number_cons, ← mul_assoc]
        have hps1 : 1 ≤ powerSum t e := by
          cases e with
          | zero => simp [powerSum]
          | succ e' => rw [powerSum]; have := Nat.one_le_pow (e' + 1) t tp; omega
        have hsz_sub : z < s * powerSum t e := lt_of_lt_of_le sz (Nat.le_mul_of_pos_right s hps1)
        have heq_sub : (s * powerSum t e) * divisorSum ((p, j) :: xs) =
            2 * ((m * t ^ e) * number ((p, j) :: xs)) + z := by
          have hds : divisorSum ((t, e) :: (p, j) :: xs) = powerSum t e * divisorSum ((p, j) :: xs) := rfl
          rw [hds, number_cons] at eq; linarith
        exact ih (by omega) (dvd_mul_of_dvd_left h315tr_m _) (by rwa [← hne_sub]) hsub_ok
          (by simp only [List.length_cons] at hmin ⊢; omega) (by omega)
          (Nat.mul_pos mp (pow_pos tp e)) hsz_sub tl rep (by omega) (by rwa [← hne_sub]) heq_sub

theorem scale_tailP {bad : ℕ → Bool} {g v_lo r_len : ℕ} {xs : Coordinates} {b m s i : ℕ}
    (hgb : ∀ z, bad z = true → z ≤ g)
    (hnr : ∀ y, r_len ≤ y → ∃ j ≤ r_len, bad (y - j) = false)
    (hvlo : g < v_lo * b) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * 48)
    (sc : ScaledP bad m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 6)
    (fuel : 220000000000 ≤ m * 13 ^ i) (ok : m < 220000000000 → bootFrac 48 1 220000000000 6 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : ScaledP bad (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have powL : 13 ≤ t ^ e := (show 13 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := widthFrac (by decide : 0 < 48) (by decide : 0 < 1) (by norm_num : 48 * 10^21 ≤ 1 * 220000000000 * 220000000000)
      ok df fit len nlt ab
    have hvlo_t : g < v_lo * t := lt_of_lt_of_le hvlo (Nat.mul_le_mul_left v_lo bt)
    have bank := large_reserveP sc hgb hnr tp hvlo_t hmult (by omega) (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powersP (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m * t ^ e * 13 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (13^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (13^j) powL)
        have h2 : m * (13 * 13^j) = m * 13^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 13^j) = m * t^e * 13^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 220000000000 → bootFrac 48 1 220000000000 6 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootFrac_extend (ok h) df h mp bt tp ep (by omega) (by norm_num) ceilingLim sm
    have hvlo_next : g < v_lo * (t + 2) := lt_of_lt_of_le hvlo_t (Nat.mul_le_mul_left v_lo (by omega))
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih hvlo_next st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

theorem solve_Hi_prime {t e r f hiR : ℕ} {ys : Coordinates}
    (ht_pr : t.Prime) (hr_pr : r.Prime) (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613)
    (htr : t < r) (hr_lt : r < hiR) (hhiR_le : hiR ≤ 795)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * t ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * t ^ e * r ^ f * number ys) < 624 * powerSum t e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * t ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) ≤ 315 * t ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) % 12 = 6)
    (hcut : ∀ u < 3 * t + 9 * r, okTR t r u = false → 2 * (t * r) + u ≤ 615 * r + 621 * t)
    (hboot : powers t 220000000000 315 624 (bootFrac 48 1 220000000000 6 5 (t + 2)) = true)
    (hwalk : checkHiT t hiR = true) :
    ∃ T ⊆ (315 * t ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys) := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have htr2 : t + 2 ≤ r := by
    obtain ⟨kt, hkt⟩ := ht_pr.odd_of_ne_two (by omega)
    obtain ⟨kr, hkr⟩ := hr_pr.odd_of_ne_two (by omega)
    omega
  have hr_hi : r < 795 := by omega
  have hbase : ScaledP (badTR t r) (315 * t * r) := scaledP_315tr ht_lo ht_hi hr_hi ht_pr hr_pr htr hcut
  have st := lift_powersP (dvd_refl _) (by positivity) hbase ht_pr (reserveP_t ht_lo ht_hi hr_hi ht_pr hr_pr htr) (e - 1)
  have sr := lift_powersP (dvd_mul_right (315 * t * r) (t ^ (e - 1))) (by positivity) st hr_pr
    (reserveP_r ht_lo hr_hi ht_pr hr_pr htr) (f - 1)
  have hsc0 : ScaledP (badTR t r) (315 * t ^ e * r ^ f) := by
    have et' : t ^ e = t * t ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    have fr' : r ^ f = r * r ^ (f - 1) := by rw [← pow_succ', show f - 1 + 1 = f by omega]
    rw [et', fr']; convert sr using 1; ring
  have hmp : 0 < 315 * t ^ e * r ^ f := by positivity
  have hpref : Prefix (r + 2) (315 * t ^ e * r ^ f) (624 * powerSum t e * powerSum r f) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h7 := h5.extend (j := 1) (by decide : 5 + 2 ≤ 7) (by decide : Nat.Prime 7)
    have ht' := h7.extend (j := e) (by omega : 7 + 2 ≤ t) ht_pr
    have hr' := ht'.extend (j := f) htr2 hr_pr
    simpa only [one_mul, show (3^2 * 5^1 * 7^1 : ℕ) = 315 by decide,
      show powerSum 3 2 * powerSum 5 1 * powerSum 7 1 = 624 by decide] using hr'
  have hfuel : 220000000000 ≤ 315 * t ^ e * r ^ f * 13 ^ 4 := by
    have hte : 311 ≤ t ^ e := ht_lo.trans (Nat.le_self_pow (by omega) t)
    have hrf : 313 ≤ r ^ f := (by omega : 313 ≤ r).trans (Nat.le_self_pow (by omega) r)
    have h1 : 315 * 311 * 313 * 13 ^ 4 ≤ 315 * t ^ e * r ^ f * 13 ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hte) hrf)
    have h2 : 220000000000 ≤ 315 * 311 * 313 * 13 ^ 4 := by norm_num
    exact h2.trans h1
  have hok : 315 * t ^ e * r ^ f < 220000000000 →
      bootFrac 48 1 220000000000 6 4 (r + 2) (315 * t ^ e * r ^ f) (624 * powerSum t e * powerSum r f) = true := by
    intro hlt
    have hlt_t : 315 * t ^ e < 220000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
    have hb_t := powers_sound (by omega) he (by decide) (by norm_num) hlt_t hboot
    have hmp_t : 0 < 315 * t ^ e := by positivity
    have hpref_t : Prefix (t + 2) (315 * t ^ e) (624 * powerSum t e) := by
      have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
      have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
      have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
      have h7 := h5.extend (j := 1) (by decide : 5 + 2 ≤ 7) (by decide : Nat.Prime 7)
      have ht' := h7.extend (j := e) (by omega : 7 + 2 ≤ t) ht_pr
      simpa only [one_mul, show (3^2 * 5^1 * 7^1 : ℕ) = 315 by decide,
        show powerSum 3 2 * powerSum 5 1 * powerSum 7 1 = 624 by decide] using ht'
    have htail_r : TailFits (t + 2) ((r, f) :: ys) := ⟨htr2, by omega, hr_pr, hr_pr.odd_of_ne_two (by omega), hf, fit⟩
    have hnlt_t : (315 * t ^ e) * number ((r, f) :: ys) < 10^21 := by rw [number_cons, ← mul_assoc]; exact hnlt
    have hab_t : 2 * ((315 * t ^ e) * number ((r, f) :: ys)) < (624 * powerSum t e) * divisorSum ((r, f) :: ys) := by
      have hds : divisorSum ((r, f) :: ys) = powerSum r f * divisorSum ys := rfl
      rw [hds, number_cons]; linarith
    have hprim_t : ∀ d ∈ ((315 * t ^ e) * number ((r, f) :: ys)).properDivisors, d.Deficient := by
      rw [number_cons, ← mul_assoc]; exact hprim
    have hrf_gt1 : 1 < r ^ f := lt_of_lt_of_le (by omega : 1 < r) (Nat.le_self_pow (by omega) r)
    have hdf_t := hpref_t.small hprim_t (dvd_mul_right ..) (lt_mul_of_one_lt_right hmp_t
      (show 1 < number ((r, f) :: ys) from hrf_gt1.trans_le (Nat.le_mul_of_pos_right _ (tail_pos fit))))
    have hpowLim := (Nat.mul_le_mul_left _ (power_min htail_r)).trans_lt hnlt_t
    have hcup := ceiling_bound (by omega : ys.length + 1 ≤ 6) hr_pos hpowLim (single_upper htail_r hab_t hdf_t rfl).1
    exact bootFrac_extend hb_t hdf_t hlt_t hmp_t htr2 hr_pr hf (by omega) (by norm_num) hcup hlt
  have hgb : ∀ z, badTR t r z = true → z ≤ 3 * t + 9 * r := fun z hz => by
    unfold badTR at hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; omega
  have hnr := noRun_badTR ht_lo ht_hi hr_hi htr
  obtain ⟨u, hu, hcov_n⟩ := scale_tailP hgb hnr (v_lo := 12) (by omega) (by decide) hsc0 hmp hpref (by omega) fit (by omega) hfuel hok hnlt hab hprim
  let z := 624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)
  by_cases hbad : badTR t r z = false
  · exact hcov_n z (by dsimp only [z]; omega) hbad
  · have hbad_t : badTR t r z = true := by cases h : badTR t r z; exact absurd h hbad; rfl
    have hz_lt : z < 3 * t + 9 * r := by unfold badTR at hbad_t; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad_t; exact hbad_t.1
    have hok_f : okTR t r z = false := by unfold badTR at hbad_t; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad_t; exact hbad_t.2
    by_contra! hnot
    obtain _ | ⟨⟨p, ep⟩, ys'⟩ := ys
    · exact absurd rfl hne
    unfold checkHiT at hwalk
    have hchr := range_sound hwalk (hr_pr.odd_of_ne_two (by omega)) htr2 hr_lt
    unfold checkHiR at hchr
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchr
    have hrough_r : rough r = true := rough_sound hr_pr (by omega)
    have hstep12 := hchr.resolve_left (by simp [hrough_r])
    have hz12 : z % 12 = 6 := hE12
    have hcbz := testStep12_sound hstep12 (by decide) hz12 (by omega) (by omega)
    unfold checkBadZ at hcbz
    rw [hok_f, Bool.false_or] at hcbz
    have hlt_tr : 315 * t ^ e * r ^ f < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (tail_pos fit)).trans_lt hnlt
    have hlt_t : 315 * t ^ e < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt_tr
    have hw_t := powers_sound (by omega) he (by decide) (by norm_num) hlt_t hcbz
    have hw := powers_sound (by omega) hf (by positivity) (by norm_num) hlt_tr hw_t
    have hz_pos : 0 < z := by dsimp only [z]; omega
    have hs_gt : z < 624 * powerSum t e * powerSum r f := by
      have ht_s : t + 1 ≤ powerSum t e := by
        have go : ∀ a, 1 ≤ a → powerSum t 1 ≤ powerSum t a := by
          intro a ha; induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with heq | hlt'
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using go e he
      have hr_s : r + 1 ≤ powerSum r f := by
        have go : ∀ a, 1 ≤ a → powerSum r 1 ≤ powerSum r a := by
          intro a ha; induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with heq | hlt'
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using go f hf
      have h1 : 624 * (t + 1) * (r + 1) ≤ 624 * powerSum t e * powerSum r f :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 624 ht_s) hr_s
      nlinarith
    have h315tr_m : 315 * t * r ∣ 315 * t ^ e * r ^ f := by
      have hte : t ∣ t ^ e := dvd_pow_self t (by omega)
      have hrf : r ∣ r ^ f := dvd_pow_self r (by omega)
      exact mul_dvd_mul (mul_dvd_mul_left 315 hte) hrf
    have heq : 624 * powerSum t e * powerSum r f * divisorSum ((p, ep) :: ys') =
        2 * (315 * t ^ e * r ^ f * number ((p, ep) :: ys')) + z := by dsimp only [z]; omega
    exact walkGcdRep_sound ht_lo ht_pr hr_pr htr (by omega) h315tr_m (fun ⟨T, hT, eT⟩ => hnot T hT eT)
      hw (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) hmp hs_gt hz_pos fit rep
      (by simp only [List.length_cons] at lu ⊢; omega) hnlt heq


set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_3_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 27 313 = true) := ⟨by decide +kernel⟩
theorem bf_bo_3 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 27 313 = true := bf_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_4_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 33 367 = true) := ⟨by decide +kernel⟩
theorem bf_bo_4 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 33 367 = true := bf_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_5_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 45 433 = true) := ⟨by decide +kernel⟩
theorem bf_bo_5 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 45 433 = true := bf_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_6_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 114 523 = true) := ⟨by decide +kernel⟩
theorem bf_bo_6 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 114 523 = true := bf_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_7_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 20 751 = true) := ⟨by decide +kernel⟩
theorem bf_bo_7 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 20 751 = true := bf_bo_7_pl.down
theorem bf_bc_8 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 60 313 = true := testOdd_split_eq (by decide) (by decide) bf_bo_3 bf_bo_4
theorem bf_bc_9 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 105 313 = true := testOdd_split_eq (by decide) (by decide) bf_bc_8 bf_bo_5
theorem bf_bc_10 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 219 313 = true := testOdd_split_eq (by decide) (by decide) bf_bc_9 bf_bo_6
theorem bf_bc_11 : testOdd (bootFracStep 48 1 220000000000 6 4 97965 194688) 239 313 = true := testOdd_split_eq (by decide) (by decide) bf_bc_10 bf_bo_7
theorem pl_eb_2 : bootFrac 48 1 220000000000 6 5 313 97965 194688 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_11
theorem pl_h1_1 : (Nat.ble 220000000000 97965 || (bootFrac 48 1 220000000000 6 5 (311+2)) 97965 194688) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_12_pl : PLift (powLoop 311 220000000000 (bootFrac 48 1 220000000000 6 5 (311+2)) 29 97965 194688 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_12 : powLoop 311 220000000000 (bootFrac 48 1 220000000000 6 5 (311+2)) 29 97965 194688 624 = true := pl_h2_12_pl.down
theorem cert_boot_t311 : powLoop 311 220000000000 (bootFrac 48 1 220000000000 6 5 (311+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_13_pl : PLift (testOdd (checkHiR 311) 20 313 = true) := ⟨by decide +kernel⟩
theorem ch_r311_13 : testOdd (checkHiR 311) 20 313 = true := ch_r311_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_14_pl : PLift (testOdd (checkHiR 311) 18 353 = true) := ⟨by decide +kernel⟩
theorem ch_r311_14 : testOdd (checkHiR 311) 18 353 = true := ch_r311_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_15_pl : PLift (testOdd (checkHiR 311) 16 389 = true) := ⟨by decide +kernel⟩
theorem ch_r311_15 : testOdd (checkHiR 311) 16 389 = true := ch_r311_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_16_pl : PLift (testOdd (checkHiR 311) 14 421 = true) := ⟨by decide +kernel⟩
theorem ch_r311_16 : testOdd (checkHiR 311) 14 421 = true := ch_r311_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_17_pl : PLift (testOdd (checkHiR 311) 15 449 = true) := ⟨by decide +kernel⟩
theorem ch_r311_17 : testOdd (checkHiR 311) 15 449 = true := ch_r311_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_18_pl : PLift (testOdd (checkHiR 311) 12 479 = true) := ⟨by decide +kernel⟩
theorem ch_r311_18 : testOdd (checkHiR 311) 12 479 = true := ch_r311_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_19_pl : PLift (testOdd (checkHiR 311) 19 503 = true) := ⟨by decide +kernel⟩
theorem ch_r311_19 : testOdd (checkHiR 311) 19 503 = true := ch_r311_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_20_pl : PLift (testOdd (checkHiR 311) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r311_20 : testOdd (checkHiR 311) 14 541 = true := ch_r311_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_21_pl : PLift (testOdd (checkHiR 311) 12 569 = true) := ⟨by decide +kernel⟩
theorem ch_r311_21 : testOdd (checkHiR 311) 12 569 = true := ch_r311_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_22_pl : PLift (testOdd (checkHiR 311) 10 593 = true) := ⟨by decide +kernel⟩
theorem ch_r311_22 : testOdd (checkHiR 311) 10 593 = true := ch_r311_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_23_pl : PLift (testOdd (checkHiR 311) 14 613 = true) := ⟨by decide +kernel⟩
theorem ch_r311_23 : testOdd (checkHiR 311) 14 613 = true := ch_r311_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_24_pl : PLift (testOdd (checkHiR 311) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r311_24 : testOdd (checkHiR 311) 6 641 = true := ch_r311_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_25_pl : PLift (testOdd (checkHiR 311) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r311_25 : testOdd (checkHiR 311) 10 653 = true := ch_r311_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_26_pl : PLift (testOdd (checkHiR 311) 9 673 = true) := ⟨by decide +kernel⟩
theorem ch_r311_26 : testOdd (checkHiR 311) 9 673 = true := ch_r311_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_27_pl : PLift (testOdd (checkHiR 311) 14 691 = true) := ⟨by decide +kernel⟩
theorem ch_r311_27 : testOdd (checkHiR 311) 14 691 = true := ch_r311_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_28_pl : PLift (testOdd (checkHiR 311) 10 719 = true) := ⟨by decide +kernel⟩
theorem ch_r311_28 : testOdd (checkHiR 311) 10 719 = true := ch_r311_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_29_pl : PLift (testOdd (checkHiR 311) 9 739 = true) := ⟨by decide +kernel⟩
theorem ch_r311_29 : testOdd (checkHiR 311) 9 739 = true := ch_r311_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_30_pl : PLift (testOdd (checkHiR 311) 8 757 = true) := ⟨by decide +kernel⟩
theorem ch_r311_30 : testOdd (checkHiR 311) 8 757 = true := ch_r311_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r311_31_pl : PLift (testOdd (checkHiR 311) 11 773 = true) := ⟨by decide +kernel⟩
theorem ch_r311_31 : testOdd (checkHiR 311) 11 773 = true := ch_r311_31_pl.down
theorem ch_rc_32 : testOdd (checkHiR 311) 38 313 = true := testOdd_split_eq (by decide) (by decide) ch_r311_13 ch_r311_14
theorem ch_rc_33 : testOdd (checkHiR 311) 54 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_32 ch_r311_15
theorem ch_rc_34 : testOdd (checkHiR 311) 68 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_33 ch_r311_16
theorem ch_rc_35 : testOdd (checkHiR 311) 83 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_34 ch_r311_17
theorem ch_rc_36 : testOdd (checkHiR 311) 95 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_35 ch_r311_18
theorem ch_rc_37 : testOdd (checkHiR 311) 114 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_36 ch_r311_19
theorem ch_rc_38 : testOdd (checkHiR 311) 128 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_37 ch_r311_20
theorem ch_rc_39 : testOdd (checkHiR 311) 140 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_38 ch_r311_21
theorem ch_rc_40 : testOdd (checkHiR 311) 150 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_39 ch_r311_22
theorem ch_rc_41 : testOdd (checkHiR 311) 164 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_40 ch_r311_23
theorem ch_rc_42 : testOdd (checkHiR 311) 170 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_41 ch_r311_24
theorem ch_rc_43 : testOdd (checkHiR 311) 180 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_42 ch_r311_25
theorem ch_rc_44 : testOdd (checkHiR 311) 189 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_43 ch_r311_26
theorem ch_rc_45 : testOdd (checkHiR 311) 203 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_44 ch_r311_27
theorem ch_rc_46 : testOdd (checkHiR 311) 213 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_45 ch_r311_28
theorem ch_rc_47 : testOdd (checkHiR 311) 222 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_46 ch_r311_29
theorem ch_rc_48 : testOdd (checkHiR 311) 230 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_47 ch_r311_30
theorem ch_rc_49 : testOdd (checkHiR 311) 241 313 = true := testOdd_split_eq (by decide) (by decide) ch_rc_48 ch_r311_31
theorem cert_walk_t311 : checkHiT 311 795 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_49
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_52_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 32 315 = true) := ⟨by decide +kernel⟩
theorem bf_bo_52 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 32 315 = true := bf_bo_52_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_53_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 32 379 = true) := ⟨by decide +kernel⟩
theorem bf_bo_53 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 32 379 = true := bf_bo_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_54_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 57 443 = true) := ⟨by decide +kernel⟩
theorem bf_bo_54 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 57 443 = true := bf_bo_54_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_55_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 117 557 = true) := ⟨by decide +kernel⟩
theorem bf_bo_55 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 117 557 = true := bf_bo_55_pl.down
theorem bf_bc_56 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 64 315 = true := testOdd_split_eq (by decide) (by decide) bf_bo_52 bf_bo_53
theorem bf_bc_57 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 121 315 = true := testOdd_split_eq (by decide) (by decide) bf_bc_56 bf_bo_54
theorem bf_bc_58 : testOdd (bootFracStep 48 1 220000000000 6 4 98595 195936) 238 315 = true := testOdd_split_eq (by decide) (by decide) bf_bc_57 bf_bo_55
theorem pl_eb_51 : bootFrac 48 1 220000000000 6 5 315 98595 195936 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_58
theorem pl_h1_50 : (Nat.ble 220000000000 98595 || (bootFrac 48 1 220000000000 6 5 (313+2)) 98595 195936) = true := or_right_true pl_eb_51
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_59_pl : PLift (powLoop 313 220000000000 (bootFrac 48 1 220000000000 6 5 (313+2)) 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_59 : powLoop 313 220000000000 (bootFrac 48 1 220000000000 6 5 (313+2)) 29 98595 195936 624 = true := pl_h2_59_pl.down
theorem cert_boot_t313 : powLoop 313 220000000000 (bootFrac 48 1 220000000000 6 5 (313+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_50 pl_h2_59
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_60_pl : PLift (testOdd (checkHiR 313) 22 315 = true) := ⟨by decide +kernel⟩
theorem ch_r313_60 : testOdd (checkHiR 313) 22 315 = true := ch_r313_60_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_61_pl : PLift (testOdd (checkHiR 313) 19 359 = true) := ⟨by decide +kernel⟩
theorem ch_r313_61 : testOdd (checkHiR 313) 19 359 = true := ch_r313_61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_62_pl : PLift (testOdd (checkHiR 313) 17 397 = true) := ⟨by decide +kernel⟩
theorem ch_r313_62 : testOdd (checkHiR 313) 17 397 = true := ch_r313_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_63_pl : PLift (testOdd (checkHiR 313) 13 431 = true) := ⟨by decide +kernel⟩
theorem ch_r313_63 : testOdd (checkHiR 313) 13 431 = true := ch_r313_63_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_64_pl : PLift (testOdd (checkHiR 313) 15 457 = true) := ⟨by decide +kernel⟩
theorem ch_r313_64 : testOdd (checkHiR 313) 15 457 = true := ch_r313_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_65_pl : PLift (testOdd (checkHiR 313) 11 487 = true) := ⟨by decide +kernel⟩
theorem ch_r313_65 : testOdd (checkHiR 313) 11 487 = true := ch_r313_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_66_pl : PLift (testOdd (checkHiR 313) 19 509 = true) := ⟨by decide +kernel⟩
theorem ch_r313_66 : testOdd (checkHiR 313) 19 509 = true := ch_r313_66_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_67_pl : PLift (testOdd (checkHiR 313) 12 547 = true) := ⟨by decide +kernel⟩
theorem ch_r313_67 : testOdd (checkHiR 313) 12 547 = true := ch_r313_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_68_pl : PLift (testOdd (checkHiR 313) 14 571 = true) := ⟨by decide +kernel⟩
theorem ch_r313_68 : testOdd (checkHiR 313) 14 571 = true := ch_r313_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_69_pl : PLift (testOdd (checkHiR 313) 9 599 = true) := ⟨by decide +kernel⟩
theorem ch_r313_69 : testOdd (checkHiR 313) 9 599 = true := ch_r313_69_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_70_pl : PLift (testOdd (checkHiR 313) 7 617 = true) := ⟨by decide +kernel⟩
theorem ch_r313_70 : testOdd (checkHiR 313) 7 617 = true := ch_r313_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_631_73_pl : PLift (testStep12 (checkBadZ 313 631) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_631_73 : testStep12 (checkBadZ 313 631) 52 6 = true := ch_z313_631_73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_80_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 4 633 = true) := ⟨by decide +kernel⟩
theorem wg_wo_80 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 4 633 = true := wg_wo_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_85_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 39878818245 79499856384) 48 643 = true) := ⟨by decide +kernel⟩
theorem wg_wo_85 : testOdd (walkGcdStep 630 313 631 3 1 39878818245 79499856384) 48 643 = true := wg_wo_85_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_86_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 39878818245 79499856384) 96 739 = true) := ⟨by decide +kernel⟩
theorem wg_wo_86 : testOdd (walkGcdStep 630 313 631 3 1 39878818245 79499856384) 96 739 = true := wg_wo_86_pl.down
theorem wg_wc_87 : testOdd (walkGcdStep 630 313 631 3 1 39878818245 79499856384) 144 643 = true := testOdd_split_eq (by decide) (by decide) wg_wo_85 wg_wo_86
theorem wg_ew_84 : walkGcdRep 630 313 631 4 1 (641+2) 39878818245 79499856384 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_87
theorem wg_wh1_83 : (Nat.ble ((10^21-1)/641+1) 39878818245 || (walkGcdRep 630 313 631 4 1 (641+2)) 39878818245 79499856384) = true := or_right_true wg_ew_84
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_88_pl : PLift (powLoop 641 ((10^21-1)/641+1) (walkGcdRep 630 313 631 4 1 (641+2)) 29 39878818245 79499856384 123831552 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_88 : powLoop 641 ((10^21-1)/641+1) (walkGcdRep 630 313 631 4 1 (641+2)) 29 39878818245 79499856384 123831552 = true := wg_wh2_88_pl.down
theorem wg_wp641_82 : powLoop 641 ((10^21-1)/641+1) (walkGcdRep 630 313 631 4 1 (641+2)) 30 62213445 123831552 123831552 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_83 wg_wh2_88
theorem wg_wo_81 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 641 = true := testOdd_one (or_right_true wg_wp641_82)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_93_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40003245135 79747519488) 53 645 = true) := ⟨by decide +kernel⟩
theorem wg_wo_93 : testOdd (walkGcdStep 630 313 631 3 1 40003245135 79747519488) 53 645 = true := wg_wo_93_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_94_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40003245135 79747519488) 88 751 = true) := ⟨by decide +kernel⟩
theorem wg_wo_94 : testOdd (walkGcdStep 630 313 631 3 1 40003245135 79747519488) 88 751 = true := wg_wo_94_pl.down
theorem wg_wc_95 : testOdd (walkGcdStep 630 313 631 3 1 40003245135 79747519488) 141 645 = true := testOdd_split_eq (by decide) (by decide) wg_wo_93 wg_wo_94
theorem wg_ew_92 : walkGcdRep 630 313 631 4 1 (643+2) 40003245135 79747519488 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_95
theorem wg_wh1_91 : (Nat.ble ((10^21-1)/643+1) 40003245135 || (walkGcdRep 630 313 631 4 1 (643+2)) 40003245135 79747519488) = true := or_right_true wg_ew_92
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_96_pl : PLift (powLoop 643 ((10^21-1)/643+1) (walkGcdRep 630 313 631 4 1 (643+2)) 29 40003245135 79747519488 123831552 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_96 : powLoop 643 ((10^21-1)/643+1) (walkGcdRep 630 313 631 4 1 (643+2)) 29 40003245135 79747519488 123831552 = true := wg_wh2_96_pl.down
theorem wg_wp643_90 : powLoop 643 ((10^21-1)/643+1) (walkGcdRep 630 313 631 4 1 (643+2)) 30 62213445 123831552 123831552 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_91 wg_wh2_96
theorem wg_wo_89 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 643 = true := testOdd_one (or_right_true wg_wp643_90)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_97_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 645 = true) := ⟨by decide +kernel⟩
theorem wg_wo_97 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 645 = true := wg_wo_97_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_102_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40252098915 80242845696) 56 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_102 : testOdd (walkGcdStep 630 313 631 3 1 40252098915 80242845696) 56 649 = true := wg_wo_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_103_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40252098915 80242845696) 83 761 = true) := ⟨by decide +kernel⟩
theorem wg_wo_103 : testOdd (walkGcdStep 630 313 631 3 1 40252098915 80242845696) 83 761 = true := wg_wo_103_pl.down
theorem wg_wc_104 : testOdd (walkGcdStep 630 313 631 3 1 40252098915 80242845696) 139 649 = true := testOdd_split_eq (by decide) (by decide) wg_wo_102 wg_wo_103
theorem wg_ew_101 : walkGcdRep 630 313 631 4 1 (647+2) 40252098915 80242845696 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_104
theorem wg_wh1_100 : (Nat.ble ((10^21-1)/647+1) 40252098915 || (walkGcdRep 630 313 631 4 1 (647+2)) 40252098915 80242845696) = true := or_right_true wg_ew_101
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_105_pl : PLift (powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 631 4 1 (647+2)) 29 40252098915 80242845696 123831552 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_105 : powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 631 4 1 (647+2)) 29 40252098915 80242845696 123831552 = true := wg_wh2_105_pl.down
theorem wg_wp647_99 : powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 631 4 1 (647+2)) 30 62213445 123831552 123831552 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_100 wg_wh2_105
theorem wg_wo_98 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 647 = true := testOdd_one (or_right_true wg_wp647_99)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_106_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 2 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_106 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 2 649 = true := wg_wo_106_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_111_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40625379585 80985835008) 66 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_111 : testOdd (walkGcdStep 630 313 631 3 1 40625379585 80985835008) 66 655 = true := wg_wo_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_112_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40625379585 80985835008) 67 787 = true) := ⟨by decide +kernel⟩
theorem wg_wo_112 : testOdd (walkGcdStep 630 313 631 3 1 40625379585 80985835008) 67 787 = true := wg_wo_112_pl.down
theorem wg_wc_113 : testOdd (walkGcdStep 630 313 631 3 1 40625379585 80985835008) 133 655 = true := testOdd_split_eq (by decide) (by decide) wg_wo_111 wg_wo_112
theorem wg_ew_110 : walkGcdRep 630 313 631 4 1 (653+2) 40625379585 80985835008 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_113
theorem wg_wh1_109 : (Nat.ble ((10^21-1)/653+1) 40625379585 || (walkGcdRep 630 313 631 4 1 (653+2)) 40625379585 80985835008) = true := or_right_true wg_ew_110
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_114_pl : PLift (powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 631 4 1 (653+2)) 29 40625379585 80985835008 123831552 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_114 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 631 4 1 (653+2)) 29 40625379585 80985835008 123831552 = true := wg_wh2_114_pl.down
theorem wg_wp653_108 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 631 4 1 (653+2)) 30 62213445 123831552 123831552 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_109 wg_wh2_114
theorem wg_wo_107 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 653 = true := testOdd_one (or_right_true wg_wp653_108)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_115_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 2 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_115 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 2 655 = true := wg_wo_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_120_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40998660255 81728824320) 75 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_120 : testOdd (walkGcdStep 630 313 631 3 1 40998660255 81728824320) 75 661 = true := wg_wo_120_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_121_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 40998660255 81728824320) 54 811 = true) := ⟨by decide +kernel⟩
theorem wg_wo_121 : testOdd (walkGcdStep 630 313 631 3 1 40998660255 81728824320) 54 811 = true := wg_wo_121_pl.down
theorem wg_wc_122 : testOdd (walkGcdStep 630 313 631 3 1 40998660255 81728824320) 129 661 = true := testOdd_split_eq (by decide) (by decide) wg_wo_120 wg_wo_121
theorem wg_ew_119 : walkGcdRep 630 313 631 4 1 (659+2) 40998660255 81728824320 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_122
theorem wg_wh1_118 : (Nat.ble ((10^21-1)/659+1) 40998660255 || (walkGcdRep 630 313 631 4 1 (659+2)) 40998660255 81728824320) = true := or_right_true wg_ew_119
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_123_pl : PLift (powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 631 4 1 (659+2)) 29 40998660255 81728824320 123831552 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_123 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 631 4 1 (659+2)) 29 40998660255 81728824320 123831552 = true := wg_wh2_123_pl.down
theorem wg_wp659_117 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 631 4 1 (659+2)) 30 62213445 123831552 123831552 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_118 wg_wh2_123
theorem wg_wo_116 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 659 = true := testOdd_one (or_right_true wg_wp659_117)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_128_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 41123087145 81976487424) 83 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_128 : testOdd (walkGcdStep 630 313 631 3 1 41123087145 81976487424) 83 663 = true := wg_wo_128_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_129_pl : PLift (testOdd (walkGcdStep 630 313 631 3 1 41123087145 81976487424) 43 829 = true) := ⟨by decide +kernel⟩
theorem wg_wo_129 : testOdd (walkGcdStep 630 313 631 3 1 41123087145 81976487424) 43 829 = true := wg_wo_129_pl.down
theorem wg_wc_130 : testOdd (walkGcdStep 630 313 631 3 1 41123087145 81976487424) 126 663 = true := testOdd_split_eq (by decide) (by decide) wg_wo_128 wg_wo_129
theorem wg_ew_127 : walkGcdRep 630 313 631 4 1 (661+2) 41123087145 81976487424 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_130
theorem wg_wh1_126 : (Nat.ble ((10^21-1)/661+1) 41123087145 || (walkGcdRep 630 313 631 4 1 (661+2)) 41123087145 81976487424) = true := or_right_true wg_ew_127
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_131_pl : PLift (powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 631 4 1 (661+2)) 29 41123087145 81976487424 123831552 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_131 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 631 4 1 (661+2)) 29 41123087145 81976487424 123831552 = true := wg_wh2_131_pl.down
theorem wg_wp661_125 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 631 4 1 (661+2)) 30 62213445 123831552 123831552 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_126 wg_wh2_131
theorem wg_wo_124 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 1 661 = true := testOdd_one (or_right_true wg_wp661_125)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_132_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 7 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_132 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 7 663 = true := wg_wo_132_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_133_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_133 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 3 677 = true := wg_wo_133_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_134_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_134 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 4 683 = true := wg_wo_134_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_135_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_135 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 5 691 = true := wg_wo_135_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_136_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 4 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_136 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 4 701 = true := wg_wo_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_137_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 5 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_137 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 5 709 = true := wg_wo_137_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_138_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 7 719 = true) := ⟨by decide +kernel⟩
theorem wg_wo_138 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 7 719 = true := wg_wo_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_139_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 9 733 = true) := ⟨by decide +kernel⟩
theorem wg_wo_139 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 9 733 = true := wg_wo_139_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_140_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 29 751 = true) := ⟨by decide +kernel⟩
theorem wg_wo_140 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 29 751 = true := wg_wo_140_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_141_pl : PLift (testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 16 809 = true) := ⟨by decide +kernel⟩
theorem wg_wo_141 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 16 809 = true := wg_wo_141_pl.down
theorem wg_wc_142 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 5 633 = true := testOdd_split_eq (by decide) (by decide) wg_wo_80 wg_wo_81
theorem wg_wc_143 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 6 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_142 wg_wo_89
theorem wg_wc_144 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 7 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_143 wg_wo_97
theorem wg_wc_145 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 8 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_144 wg_wo_98
theorem wg_wc_146 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 10 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_145 wg_wo_106
theorem wg_wc_147 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 11 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_146 wg_wo_107
theorem wg_wc_148 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 13 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_147 wg_wo_115
theorem wg_wc_149 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 14 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_148 wg_wo_116
theorem wg_wc_150 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 15 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_149 wg_wo_124
theorem wg_wc_151 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 22 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_150 wg_wo_132
theorem wg_wc_152 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 25 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_151 wg_wo_133
theorem wg_wc_153 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 29 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_152 wg_wo_134
theorem wg_wc_154 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 34 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_153 wg_wo_135
theorem wg_wc_155 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 38 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_154 wg_wo_136
theorem wg_wc_156 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 43 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_155 wg_wo_137
theorem wg_wc_157 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 50 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_156 wg_wo_138
theorem wg_wc_158 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 59 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_157 wg_wo_139
theorem wg_wc_159 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 88 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_158 wg_wo_140
theorem wg_wc_160 : testOdd (walkGcdStep 630 313 631 4 2 62213445 123831552) 104 633 = true := testOdd_split_eq (by decide) (by decide) wg_wc_159 wg_wo_141
theorem pl_eb_79 : walkGcdRep 630 313 631 5 2 633 62213445 123831552 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_160
theorem pl_h1_78 : (Nat.ble 1000000000000000000000 62213445 || (walkGcdRep 630 313 631 5 2 633) 62213445 123831552) = true := or_right_true pl_eb_79
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_161_pl : PLift (powLoop 631 1000000000000000000000 (walkGcdRep 630 313 631 5 2 633) 29 62213445 123831552 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_161 : powLoop 631 1000000000000000000000 (walkGcdRep 630 313 631 5 2 633) 29 62213445 123831552 195936 = true := pl_h2_161_pl.down
theorem pl_eb_77 : powLoop 631 1000000000000000000000 (walkGcdRep 630 313 631 5 2 633) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_78 pl_h2_161
theorem pl_h1_76 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r631_z630 98595 195936) = true := or_right_true pl_eb_77
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_162_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r631_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_162 : powLoop 313 1000000000000000000000 scanW_t313_r631_z630 29 98595 195936 624 = true := pl_h2_162_pl.down
theorem ch_w313_631_630_75 : powLoop 313 1000000000000000000000 scanW_t313_r631_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_76 pl_h2_162
theorem ch_z313_631_74 : testStep12 (checkBadZ 313 631) 1 630 = true := testStep12_one (or_right_true ch_w313_631_630_75)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_631_163_pl : PLift (testStep12 (checkBadZ 313 631) 498 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_631_163 : testStep12 (checkBadZ 313 631) 498 642 = true := ch_z313_631_163_pl.down
theorem ch_zc_164 : testStep12 (checkBadZ 313 631) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_631_73 ch_z313_631_74
theorem ch_zc_165 : testStep12 (checkBadZ 313 631) 551 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_164 ch_z313_631_163
theorem ch_rh313_631_72 : checkHiR 313 631 = true := or_right_true ch_zc_165
theorem ch_r313_71 : testOdd (checkHiR 313) 1 631 = true := testOdd_one ch_rh313_631_72
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_166_pl : PLift (testOdd (checkHiR 313) 4 633 = true) := ⟨by decide +kernel⟩
theorem ch_r313_166 : testOdd (checkHiR 313) 4 633 = true := ch_r313_166_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_641_169_pl : PLift (testStep12 (checkBadZ 313 641) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_641_169 : testStep12 (checkBadZ 313 641) 52 6 = true := ch_z313_641_169_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_180_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 40637210985 81009347328) 56 645 = true) := ⟨by decide +kernel⟩
theorem wg_wo_180 : testOdd (walkGcdStep 630 313 641 3 1 40637210985 81009347328) 56 645 = true := wg_wo_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_181_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 40637210985 81009347328) 82 757 = true) := ⟨by decide +kernel⟩
theorem wg_wo_181 : testOdd (walkGcdStep 630 313 641 3 1 40637210985 81009347328) 82 757 = true := wg_wo_181_pl.down
theorem wg_wc_182 : testOdd (walkGcdStep 630 313 641 3 1 40637210985 81009347328) 138 645 = true := testOdd_split_eq (by decide) (by decide) wg_wo_180 wg_wo_181
theorem wg_ew_179 : walkGcdRep 630 313 641 4 1 (643+2) 40637210985 81009347328 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_182
theorem wg_wh1_178 : (Nat.ble ((10^21-1)/643+1) 40637210985 || (walkGcdRep 630 313 641 4 1 (643+2)) 40637210985 81009347328) = true := or_right_true wg_ew_179
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_183_pl : PLift (powLoop 643 ((10^21-1)/643+1) (walkGcdRep 630 313 641 4 1 (643+2)) 29 40637210985 81009347328 125790912 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_183 : powLoop 643 ((10^21-1)/643+1) (walkGcdRep 630 313 641 4 1 (643+2)) 29 40637210985 81009347328 125790912 = true := wg_wh2_183_pl.down
theorem wg_wp643_177 : powLoop 643 ((10^21-1)/643+1) (walkGcdRep 630 313 641 4 1 (643+2)) 30 63199395 125790912 125790912 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_178 wg_wh2_183
theorem wg_wo_176 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 643 = true := testOdd_one (or_right_true wg_wp643_177)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_184_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 645 = true) := ⟨by decide +kernel⟩
theorem wg_wo_184 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 645 = true := wg_wo_184_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_189_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 40890008565 81512510976) 60 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_189 : testOdd (walkGcdStep 630 313 641 3 1 40890008565 81512510976) 60 649 = true := wg_wo_189_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_190_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 40890008565 81512510976) 75 769 = true) := ⟨by decide +kernel⟩
theorem wg_wo_190 : testOdd (walkGcdStep 630 313 641 3 1 40890008565 81512510976) 75 769 = true := wg_wo_190_pl.down
theorem wg_wc_191 : testOdd (walkGcdStep 630 313 641 3 1 40890008565 81512510976) 135 649 = true := testOdd_split_eq (by decide) (by decide) wg_wo_189 wg_wo_190
theorem wg_ew_188 : walkGcdRep 630 313 641 4 1 (647+2) 40890008565 81512510976 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_191
theorem wg_wh1_187 : (Nat.ble ((10^21-1)/647+1) 40890008565 || (walkGcdRep 630 313 641 4 1 (647+2)) 40890008565 81512510976) = true := or_right_true wg_ew_188
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_192_pl : PLift (powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 641 4 1 (647+2)) 29 40890008565 81512510976 125790912 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_192 : powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 641 4 1 (647+2)) 29 40890008565 81512510976 125790912 = true := wg_wh2_192_pl.down
theorem wg_wp647_186 : powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 641 4 1 (647+2)) 30 63199395 125790912 125790912 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_187 wg_wh2_192
theorem wg_wo_185 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 647 = true := testOdd_one (or_right_true wg_wp647_186)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_193_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 2 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_193 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 2 649 = true := wg_wo_193_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_198_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 41269204935 82267256448) 71 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_198 : testOdd (walkGcdStep 630 313 641 3 1 41269204935 82267256448) 71 655 = true := wg_wo_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_199_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 41269204935 82267256448) 59 797 = true) := ⟨by decide +kernel⟩
theorem wg_wo_199 : testOdd (walkGcdStep 630 313 641 3 1 41269204935 82267256448) 59 797 = true := wg_wo_199_pl.down
theorem wg_wc_200 : testOdd (walkGcdStep 630 313 641 3 1 41269204935 82267256448) 130 655 = true := testOdd_split_eq (by decide) (by decide) wg_wo_198 wg_wo_199
theorem wg_ew_197 : walkGcdRep 630 313 641 4 1 (653+2) 41269204935 82267256448 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_200
theorem wg_wh1_196 : (Nat.ble ((10^21-1)/653+1) 41269204935 || (walkGcdRep 630 313 641 4 1 (653+2)) 41269204935 82267256448) = true := or_right_true wg_ew_197
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_201_pl : PLift (powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 641 4 1 (653+2)) 29 41269204935 82267256448 125790912 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_201 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 641 4 1 (653+2)) 29 41269204935 82267256448 125790912 = true := wg_wh2_201_pl.down
theorem wg_wp653_195 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 641 4 1 (653+2)) 30 63199395 125790912 125790912 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_196 wg_wh2_201
theorem wg_wo_194 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 653 = true := testOdd_one (or_right_true wg_wp653_195)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_202_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 2 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_202 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 2 655 = true := wg_wo_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_207_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 41648401305 83022001920) 83 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_207 : testOdd (walkGcdStep 630 313 641 3 1 41648401305 83022001920) 83 661 = true := wg_wo_207_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_208_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 41648401305 83022001920) 43 827 = true) := ⟨by decide +kernel⟩
theorem wg_wo_208 : testOdd (walkGcdStep 630 313 641 3 1 41648401305 83022001920) 43 827 = true := wg_wo_208_pl.down
theorem wg_wc_209 : testOdd (walkGcdStep 630 313 641 3 1 41648401305 83022001920) 126 661 = true := testOdd_split_eq (by decide) (by decide) wg_wo_207 wg_wo_208
theorem wg_ew_206 : walkGcdRep 630 313 641 4 1 (659+2) 41648401305 83022001920 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_209
theorem wg_wh1_205 : (Nat.ble ((10^21-1)/659+1) 41648401305 || (walkGcdRep 630 313 641 4 1 (659+2)) 41648401305 83022001920) = true := or_right_true wg_ew_206
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_210_pl : PLift (powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 641 4 1 (659+2)) 29 41648401305 83022001920 125790912 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_210 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 641 4 1 (659+2)) 29 41648401305 83022001920 125790912 = true := wg_wh2_210_pl.down
theorem wg_wp659_204 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 641 4 1 (659+2)) 30 63199395 125790912 125790912 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_205 wg_wh2_210
theorem wg_wo_203 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 659 = true := testOdd_one (or_right_true wg_wp659_204)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_215_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 41774800095 83273583744) 95 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_215 : testOdd (walkGcdStep 630 313 641 3 1 41774800095 83273583744) 95 663 = true := wg_wo_215_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_216_pl : PLift (testOdd (walkGcdStep 630 313 641 3 1 41774800095 83273583744) 28 853 = true) := ⟨by decide +kernel⟩
theorem wg_wo_216 : testOdd (walkGcdStep 630 313 641 3 1 41774800095 83273583744) 28 853 = true := wg_wo_216_pl.down
theorem wg_wc_217 : testOdd (walkGcdStep 630 313 641 3 1 41774800095 83273583744) 123 663 = true := testOdd_split_eq (by decide) (by decide) wg_wo_215 wg_wo_216
theorem wg_ew_214 : walkGcdRep 630 313 641 4 1 (661+2) 41774800095 83273583744 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_217
theorem wg_wh1_213 : (Nat.ble ((10^21-1)/661+1) 41774800095 || (walkGcdRep 630 313 641 4 1 (661+2)) 41774800095 83273583744) = true := or_right_true wg_ew_214
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_218_pl : PLift (powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 641 4 1 (661+2)) 29 41774800095 83273583744 125790912 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_218 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 641 4 1 (661+2)) 29 41774800095 83273583744 125790912 = true := wg_wh2_218_pl.down
theorem wg_wp661_212 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 641 4 1 (661+2)) 30 63199395 125790912 125790912 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_213 wg_wh2_218
theorem wg_wo_211 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 1 661 = true := testOdd_one (or_right_true wg_wp661_212)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_219_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 7 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_219 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 7 663 = true := wg_wo_219_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_220_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_220 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 3 677 = true := wg_wo_220_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_221_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_221 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 4 683 = true := wg_wo_221_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_222_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_222 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 5 691 = true := wg_wo_222_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_223_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 4 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_223 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 4 701 = true := wg_wo_223_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_224_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 9 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_224 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 9 709 = true := wg_wo_224_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_225_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 6 727 = true) := ⟨by decide +kernel⟩
theorem wg_wo_225 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 6 727 = true := wg_wo_225_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_226_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 11 739 = true) := ⟨by decide +kernel⟩
theorem wg_wo_226 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 11 739 = true := wg_wo_226_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_227_pl : PLift (testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 36 761 = true) := ⟨by decide +kernel⟩
theorem wg_wo_227 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 36 761 = true := wg_wo_227_pl.down
theorem wg_wc_228 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 2 643 = true := testOdd_split_eq (by decide) (by decide) wg_wo_176 wg_wo_184
theorem wg_wc_229 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 3 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_228 wg_wo_185
theorem wg_wc_230 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 5 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_229 wg_wo_193
theorem wg_wc_231 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 6 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_230 wg_wo_194
theorem wg_wc_232 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 8 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_231 wg_wo_202
theorem wg_wc_233 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 9 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_232 wg_wo_203
theorem wg_wc_234 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 10 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_233 wg_wo_211
theorem wg_wc_235 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 17 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_234 wg_wo_219
theorem wg_wc_236 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 20 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_235 wg_wo_220
theorem wg_wc_237 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 24 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_236 wg_wo_221
theorem wg_wc_238 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 29 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_237 wg_wo_222
theorem wg_wc_239 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 33 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_238 wg_wo_223
theorem wg_wc_240 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 42 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_239 wg_wo_224
theorem wg_wc_241 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 48 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_240 wg_wo_225
theorem wg_wc_242 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 59 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_241 wg_wo_226
theorem wg_wc_243 : testOdd (walkGcdStep 630 313 641 4 2 63199395 125790912) 95 643 = true := testOdd_split_eq (by decide) (by decide) wg_wc_242 wg_wo_227
theorem pl_eb_175 : walkGcdRep 630 313 641 5 2 643 63199395 125790912 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_243
theorem pl_h1_174 : (Nat.ble 1000000000000000000000 63199395 || (walkGcdRep 630 313 641 5 2 643) 63199395 125790912) = true := or_right_true pl_eb_175
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_244_pl : PLift (powLoop 641 1000000000000000000000 (walkGcdRep 630 313 641 5 2 643) 29 63199395 125790912 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_244 : powLoop 641 1000000000000000000000 (walkGcdRep 630 313 641 5 2 643) 29 63199395 125790912 195936 = true := pl_h2_244_pl.down
theorem pl_eb_173 : powLoop 641 1000000000000000000000 (walkGcdRep 630 313 641 5 2 643) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_174 pl_h2_244
theorem pl_h1_172 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r641_z630 98595 195936) = true := or_right_true pl_eb_173
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_245_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r641_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_245 : powLoop 313 1000000000000000000000 scanW_t313_r641_z630 29 98595 195936 624 = true := pl_h2_245_pl.down
theorem ch_w313_641_630_171 : powLoop 313 1000000000000000000000 scanW_t313_r641_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_172 pl_h2_245
theorem ch_z313_641_170 : testStep12 (checkBadZ 313 641) 1 630 = true := testStep12_one (or_right_true ch_w313_641_630_171)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_641_246_pl : PLift (testStep12 (checkBadZ 313 641) 506 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_641_246 : testStep12 (checkBadZ 313 641) 506 642 = true := ch_z313_641_246_pl.down
theorem ch_zc_247 : testStep12 (checkBadZ 313 641) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_641_169 ch_z313_641_170
theorem ch_zc_248 : testStep12 (checkBadZ 313 641) 559 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_247 ch_z313_641_246
theorem ch_rh313_641_168 : checkHiR 313 641 = true := or_right_true ch_zc_248
theorem ch_r313_167 : testOdd (checkHiR 313) 1 641 = true := testOdd_one ch_rh313_641_168
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_643_251_pl : PLift (testStep12 (checkBadZ 313 643) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_643_251 : testStep12 (checkBadZ 313 643) 52 6 = true := ch_z313_643_251_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_258_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 1 645 = true) := ⟨by decide +kernel⟩
theorem wg_wo_258 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 1 645 = true := wg_wo_258_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_263_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41017590495 81766444032) 60 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_263 : testOdd (walkGcdStep 630 313 643 3 1 41017590495 81766444032) 60 649 = true := wg_wo_263_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_264_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41017590495 81766444032) 75 769 = true) := ⟨by decide +kernel⟩
theorem wg_wo_264 : testOdd (walkGcdStep 630 313 643 3 1 41017590495 81766444032) 75 769 = true := wg_wo_264_pl.down
theorem wg_wc_265 : testOdd (walkGcdStep 630 313 643 3 1 41017590495 81766444032) 135 649 = true := testOdd_split_eq (by decide) (by decide) wg_wo_263 wg_wo_264
theorem wg_ew_262 : walkGcdRep 630 313 643 4 1 (647+2) 41017590495 81766444032 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_265
theorem wg_wh1_261 : (Nat.ble ((10^21-1)/647+1) 41017590495 || (walkGcdRep 630 313 643 4 1 (647+2)) 41017590495 81766444032) = true := or_right_true wg_ew_262
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_266_pl : PLift (powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 643 4 1 (647+2)) 29 41017590495 81766444032 126182784 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_266 : powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 643 4 1 (647+2)) 29 41017590495 81766444032 126182784 = true := wg_wh2_266_pl.down
theorem wg_wp647_260 : powLoop 647 ((10^21-1)/647+1) (walkGcdRep 630 313 643 4 1 (647+2)) 30 63396585 126182784 126182784 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_261 wg_wh2_266
theorem wg_wo_259 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 1 647 = true := testOdd_one (or_right_true wg_wp647_260)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_267_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 2 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_267 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 2 649 = true := wg_wo_267_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_272_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41397970005 82523540736) 77 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_272 : testOdd (walkGcdStep 630 313 643 3 1 41397970005 82523540736) 77 655 = true := wg_wo_272_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_273_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41397970005 82523540736) 52 809 = true) := ⟨by decide +kernel⟩
theorem wg_wo_273 : testOdd (walkGcdStep 630 313 643 3 1 41397970005 82523540736) 52 809 = true := wg_wo_273_pl.down
theorem wg_wc_274 : testOdd (walkGcdStep 630 313 643 3 1 41397970005 82523540736) 129 655 = true := testOdd_split_eq (by decide) (by decide) wg_wo_272 wg_wo_273
theorem wg_ew_271 : walkGcdRep 630 313 643 4 1 (653+2) 41397970005 82523540736 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_274
theorem wg_wh1_270 : (Nat.ble ((10^21-1)/653+1) 41397970005 || (walkGcdRep 630 313 643 4 1 (653+2)) 41397970005 82523540736) = true := or_right_true wg_ew_271
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_275_pl : PLift (powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 643 4 1 (653+2)) 29 41397970005 82523540736 126182784 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_275 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 643 4 1 (653+2)) 29 41397970005 82523540736 126182784 = true := wg_wh2_275_pl.down
theorem wg_wp653_269 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 643 4 1 (653+2)) 30 63396585 126182784 126182784 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_270 wg_wh2_275
theorem wg_wo_268 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 1 653 = true := testOdd_one (or_right_true wg_wp653_269)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_276_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 2 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_276 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 2 655 = true := wg_wo_276_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_281_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41778349515 83280637440) 82 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_281 : testOdd (walkGcdStep 630 313 643 3 1 41778349515 83280637440) 82 661 = true := wg_wo_281_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_282_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41778349515 83280637440) 42 825 = true) := ⟨by decide +kernel⟩
theorem wg_wo_282 : testOdd (walkGcdStep 630 313 643 3 1 41778349515 83280637440) 42 825 = true := wg_wo_282_pl.down
theorem wg_wc_283 : testOdd (walkGcdStep 630 313 643 3 1 41778349515 83280637440) 124 661 = true := testOdd_split_eq (by decide) (by decide) wg_wo_281 wg_wo_282
theorem wg_ew_280 : walkGcdRep 630 313 643 4 1 (659+2) 41778349515 83280637440 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_283
theorem wg_wh1_279 : (Nat.ble ((10^21-1)/659+1) 41778349515 || (walkGcdRep 630 313 643 4 1 (659+2)) 41778349515 83280637440) = true := or_right_true wg_ew_280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_284_pl : PLift (powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 643 4 1 (659+2)) 29 41778349515 83280637440 126182784 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_284 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 643 4 1 (659+2)) 29 41778349515 83280637440 126182784 = true := wg_wh2_284_pl.down
theorem wg_wp659_278 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 643 4 1 (659+2)) 30 63396585 126182784 126182784 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_279 wg_wh2_284
theorem wg_wo_277 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 1 659 = true := testOdd_one (or_right_true wg_wp659_278)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_289_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41905142685 83533003008) 97 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_289 : testOdd (walkGcdStep 630 313 643 3 1 41905142685 83533003008) 97 663 = true := wg_wo_289_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_290_pl : PLift (testOdd (walkGcdStep 630 313 643 3 1 41905142685 83533003008) 26 857 = true) := ⟨by decide +kernel⟩
theorem wg_wo_290 : testOdd (walkGcdStep 630 313 643 3 1 41905142685 83533003008) 26 857 = true := wg_wo_290_pl.down
theorem wg_wc_291 : testOdd (walkGcdStep 630 313 643 3 1 41905142685 83533003008) 123 663 = true := testOdd_split_eq (by decide) (by decide) wg_wo_289 wg_wo_290
theorem wg_ew_288 : walkGcdRep 630 313 643 4 1 (661+2) 41905142685 83533003008 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_291
theorem wg_wh1_287 : (Nat.ble ((10^21-1)/661+1) 41905142685 || (walkGcdRep 630 313 643 4 1 (661+2)) 41905142685 83533003008) = true := or_right_true wg_ew_288
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_292_pl : PLift (powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 643 4 1 (661+2)) 29 41905142685 83533003008 126182784 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_292 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 643 4 1 (661+2)) 29 41905142685 83533003008 126182784 = true := wg_wh2_292_pl.down
theorem wg_wp661_286 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 643 4 1 (661+2)) 30 63396585 126182784 126182784 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_287 wg_wh2_292
theorem wg_wo_285 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 1 661 = true := testOdd_one (or_right_true wg_wp661_286)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_293_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 7 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_293 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 7 663 = true := wg_wo_293_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_294_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_294 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 3 677 = true := wg_wo_294_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_295_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_295 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 4 683 = true := wg_wo_295_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_296_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_296 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 5 691 = true := wg_wo_296_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_297_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 4 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_297 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 4 701 = true := wg_wo_297_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_298_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 9 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_298 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 9 709 = true := wg_wo_298_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_299_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 8 727 = true) := ⟨by decide +kernel⟩
theorem wg_wo_299 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 8 727 = true := wg_wo_299_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_300_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 22 743 = true) := ⟨by decide +kernel⟩
theorem wg_wo_300 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 22 743 = true := wg_wo_300_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_301_pl : PLift (testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 23 787 = true) := ⟨by decide +kernel⟩
theorem wg_wo_301 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 23 787 = true := wg_wo_301_pl.down
theorem wg_wc_302 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 2 645 = true := testOdd_split_eq (by decide) (by decide) wg_wo_258 wg_wo_259
theorem wg_wc_303 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 4 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_302 wg_wo_267
theorem wg_wc_304 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 5 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_303 wg_wo_268
theorem wg_wc_305 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 7 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_304 wg_wo_276
theorem wg_wc_306 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 8 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_305 wg_wo_277
theorem wg_wc_307 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 9 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_306 wg_wo_285
theorem wg_wc_308 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 16 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_307 wg_wo_293
theorem wg_wc_309 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 19 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_308 wg_wo_294
theorem wg_wc_310 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 23 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_309 wg_wo_295
theorem wg_wc_311 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 28 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_310 wg_wo_296
theorem wg_wc_312 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 32 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_311 wg_wo_297
theorem wg_wc_313 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 41 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_312 wg_wo_298
theorem wg_wc_314 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 49 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_313 wg_wo_299
theorem wg_wc_315 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 71 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_314 wg_wo_300
theorem wg_wc_316 : testOdd (walkGcdStep 630 313 643 4 2 63396585 126182784) 94 645 = true := testOdd_split_eq (by decide) (by decide) wg_wc_315 wg_wo_301
theorem pl_eb_257 : walkGcdRep 630 313 643 5 2 645 63396585 126182784 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_316
theorem pl_h1_256 : (Nat.ble 1000000000000000000000 63396585 || (walkGcdRep 630 313 643 5 2 645) 63396585 126182784) = true := or_right_true pl_eb_257
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_317_pl : PLift (powLoop 643 1000000000000000000000 (walkGcdRep 630 313 643 5 2 645) 29 63396585 126182784 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_317 : powLoop 643 1000000000000000000000 (walkGcdRep 630 313 643 5 2 645) 29 63396585 126182784 195936 = true := pl_h2_317_pl.down
theorem pl_eb_255 : powLoop 643 1000000000000000000000 (walkGcdRep 630 313 643 5 2 645) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_256 pl_h2_317
theorem pl_h1_254 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r643_z630 98595 195936) = true := or_right_true pl_eb_255
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_318_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r643_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_318 : powLoop 313 1000000000000000000000 scanW_t313_r643_z630 29 98595 195936 624 = true := pl_h2_318_pl.down
theorem ch_w313_643_630_253 : powLoop 313 1000000000000000000000 scanW_t313_r643_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_254 pl_h2_318
theorem ch_z313_643_252 : testStep12 (checkBadZ 313 643) 1 630 = true := testStep12_one (or_right_true ch_w313_643_630_253)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_643_319_pl : PLift (testStep12 (checkBadZ 313 643) 507 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_643_319 : testStep12 (checkBadZ 313 643) 507 642 = true := ch_z313_643_319_pl.down
theorem ch_zc_320 : testStep12 (checkBadZ 313 643) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_643_251 ch_z313_643_252
theorem ch_zc_321 : testStep12 (checkBadZ 313 643) 560 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_320 ch_z313_643_319
theorem ch_rh313_643_250 : checkHiR 313 643 = true := or_right_true ch_zc_321
theorem ch_r313_249 : testOdd (checkHiR 313) 1 643 = true := testOdd_one ch_rh313_643_250
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_322_pl : PLift (testOdd (checkHiR 313) 1 645 = true) := ⟨by decide +kernel⟩
theorem ch_r313_322 : testOdd (checkHiR 313) 1 645 = true := ch_r313_322_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_647_325_pl : PLift (testStep12 (checkBadZ 313 647) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_647_325 : testStep12 (checkBadZ 313 647) 52 6 = true := ch_z313_647_325_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_332_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 2 649 = true) := ⟨by decide +kernel⟩
theorem wg_wo_332 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 2 649 = true := wg_wo_332_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_337_pl : PLift (testOdd (walkGcdStep 630 313 647 3 1 41655500145 83036109312) 77 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_337 : testOdd (walkGcdStep 630 313 647 3 1 41655500145 83036109312) 77 655 = true := wg_wo_337_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_338_pl : PLift (testOdd (walkGcdStep 630 313 647 3 1 41655500145 83036109312) 52 809 = true) := ⟨by decide +kernel⟩
theorem wg_wo_338 : testOdd (walkGcdStep 630 313 647 3 1 41655500145 83036109312) 52 809 = true := wg_wo_338_pl.down
theorem wg_wc_339 : testOdd (walkGcdStep 630 313 647 3 1 41655500145 83036109312) 129 655 = true := testOdd_split_eq (by decide) (by decide) wg_wo_337 wg_wo_338
theorem wg_ew_336 : walkGcdRep 630 313 647 4 1 (653+2) 41655500145 83036109312 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_339
theorem wg_wh1_335 : (Nat.ble ((10^21-1)/653+1) 41655500145 || (walkGcdRep 630 313 647 4 1 (653+2)) 41655500145 83036109312) = true := or_right_true wg_ew_336
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_340_pl : PLift (powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 647 4 1 (653+2)) 29 41655500145 83036109312 126966528 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_340 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 647 4 1 (653+2)) 29 41655500145 83036109312 126966528 = true := wg_wh2_340_pl.down
theorem wg_wp653_334 : powLoop 653 ((10^21-1)/653+1) (walkGcdRep 630 313 647 4 1 (653+2)) 30 63790965 126966528 126966528 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_335 wg_wh2_340
theorem wg_wo_333 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 1 653 = true := testOdd_one (or_right_true wg_wp653_334)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_341_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 2 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_341 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 2 655 = true := wg_wo_341_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_346_pl : PLift (testOdd (walkGcdStep 630 313 647 3 1 42038245935 83797908480) 84 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_346 : testOdd (walkGcdStep 630 313 647 3 1 42038245935 83797908480) 84 661 = true := wg_wo_346_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_347_pl : PLift (testOdd (walkGcdStep 630 313 647 3 1 42038245935 83797908480) 39 829 = true) := ⟨by decide +kernel⟩
theorem wg_wo_347 : testOdd (walkGcdStep 630 313 647 3 1 42038245935 83797908480) 39 829 = true := wg_wo_347_pl.down
theorem wg_wc_348 : testOdd (walkGcdStep 630 313 647 3 1 42038245935 83797908480) 123 661 = true := testOdd_split_eq (by decide) (by decide) wg_wo_346 wg_wo_347
theorem wg_ew_345 : walkGcdRep 630 313 647 4 1 (659+2) 42038245935 83797908480 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_348
theorem wg_wh1_344 : (Nat.ble ((10^21-1)/659+1) 42038245935 || (walkGcdRep 630 313 647 4 1 (659+2)) 42038245935 83797908480) = true := or_right_true wg_ew_345
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_349_pl : PLift (powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 647 4 1 (659+2)) 29 42038245935 83797908480 126966528 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_349 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 647 4 1 (659+2)) 29 42038245935 83797908480 126966528 = true := wg_wh2_349_pl.down
theorem wg_wp659_343 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 647 4 1 (659+2)) 30 63790965 126966528 126966528 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_344 wg_wh2_349
theorem wg_wo_342 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 1 659 = true := testOdd_one (or_right_true wg_wp659_343)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_354_pl : PLift (testOdd (walkGcdStep 630 313 647 3 1 42165827865 84051841536) 100 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_354 : testOdd (walkGcdStep 630 313 647 3 1 42165827865 84051841536) 100 663 = true := wg_wo_354_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_355_pl : PLift (testOdd (walkGcdStep 630 313 647 3 1 42165827865 84051841536) 22 863 = true) := ⟨by decide +kernel⟩
theorem wg_wo_355 : testOdd (walkGcdStep 630 313 647 3 1 42165827865 84051841536) 22 863 = true := wg_wo_355_pl.down
theorem wg_wc_356 : testOdd (walkGcdStep 630 313 647 3 1 42165827865 84051841536) 122 663 = true := testOdd_split_eq (by decide) (by decide) wg_wo_354 wg_wo_355
theorem wg_ew_353 : walkGcdRep 630 313 647 4 1 (661+2) 42165827865 84051841536 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_356
theorem wg_wh1_352 : (Nat.ble ((10^21-1)/661+1) 42165827865 || (walkGcdRep 630 313 647 4 1 (661+2)) 42165827865 84051841536) = true := or_right_true wg_ew_353
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_357_pl : PLift (powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 647 4 1 (661+2)) 29 42165827865 84051841536 126966528 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_357 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 647 4 1 (661+2)) 29 42165827865 84051841536 126966528 = true := wg_wh2_357_pl.down
theorem wg_wp661_351 : powLoop 661 ((10^21-1)/661+1) (walkGcdRep 630 313 647 4 1 (661+2)) 30 63790965 126966528 126966528 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_352 wg_wh2_357
theorem wg_wo_350 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 1 661 = true := testOdd_one (or_right_true wg_wp661_351)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_358_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 7 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_358 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 7 663 = true := wg_wo_358_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_359_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_359 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 3 677 = true := wg_wo_359_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_360_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_360 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 4 683 = true := wg_wo_360_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_361_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_361 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 5 691 = true := wg_wo_361_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_362_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 4 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_362 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 4 701 = true := wg_wo_362_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_363_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 9 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_363 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 9 709 = true := wg_wo_363_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_364_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 8 727 = true) := ⟨by decide +kernel⟩
theorem wg_wo_364 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 8 727 = true := wg_wo_364_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_365_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 27 743 = true) := ⟨by decide +kernel⟩
theorem wg_wo_365 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 27 743 = true := wg_wo_365_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_366_pl : PLift (testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 18 797 = true) := ⟨by decide +kernel⟩
theorem wg_wo_366 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 18 797 = true := wg_wo_366_pl.down
theorem wg_wc_367 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 3 649 = true := testOdd_split_eq (by decide) (by decide) wg_wo_332 wg_wo_333
theorem wg_wc_368 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 5 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_367 wg_wo_341
theorem wg_wc_369 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 6 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_368 wg_wo_342
theorem wg_wc_370 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 7 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_369 wg_wo_350
theorem wg_wc_371 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 14 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_370 wg_wo_358
theorem wg_wc_372 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 17 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_371 wg_wo_359
theorem wg_wc_373 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 21 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_372 wg_wo_360
theorem wg_wc_374 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 26 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_373 wg_wo_361
theorem wg_wc_375 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 30 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_374 wg_wo_362
theorem wg_wc_376 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 39 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_375 wg_wo_363
theorem wg_wc_377 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 47 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_376 wg_wo_364
theorem wg_wc_378 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 74 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_377 wg_wo_365
theorem wg_wc_379 : testOdd (walkGcdStep 630 313 647 4 2 63790965 126966528) 92 649 = true := testOdd_split_eq (by decide) (by decide) wg_wc_378 wg_wo_366
theorem pl_eb_331 : walkGcdRep 630 313 647 5 2 649 63790965 126966528 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_379
theorem pl_h1_330 : (Nat.ble 1000000000000000000000 63790965 || (walkGcdRep 630 313 647 5 2 649) 63790965 126966528) = true := or_right_true pl_eb_331
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_380_pl : PLift (powLoop 647 1000000000000000000000 (walkGcdRep 630 313 647 5 2 649) 29 63790965 126966528 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_380 : powLoop 647 1000000000000000000000 (walkGcdRep 630 313 647 5 2 649) 29 63790965 126966528 195936 = true := pl_h2_380_pl.down
theorem pl_eb_329 : powLoop 647 1000000000000000000000 (walkGcdRep 630 313 647 5 2 649) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_330 pl_h2_380
theorem pl_h1_328 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r647_z630 98595 195936) = true := or_right_true pl_eb_329
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_381_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r647_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_381 : powLoop 313 1000000000000000000000 scanW_t313_r647_z630 29 98595 195936 624 = true := pl_h2_381_pl.down
theorem ch_w313_647_630_327 : powLoop 313 1000000000000000000000 scanW_t313_r647_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_328 pl_h2_381
theorem ch_z313_647_326 : testStep12 (checkBadZ 313 647) 1 630 = true := testStep12_one (or_right_true ch_w313_647_630_327)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_647_382_pl : PLift (testStep12 (checkBadZ 313 647) 510 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_647_382 : testStep12 (checkBadZ 313 647) 510 642 = true := ch_z313_647_382_pl.down
theorem ch_zc_383 : testStep12 (checkBadZ 313 647) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_647_325 ch_z313_647_326
theorem ch_zc_384 : testStep12 (checkBadZ 313 647) 563 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_383 ch_z313_647_382
theorem ch_rh313_647_324 : checkHiR 313 647 = true := or_right_true ch_zc_384
theorem ch_r313_323 : testOdd (checkHiR 313) 1 647 = true := testOdd_one ch_rh313_647_324
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_385_pl : PLift (testOdd (checkHiR 313) 2 649 = true) := ⟨by decide +kernel⟩
theorem ch_r313_385 : testOdd (checkHiR 313) 2 649 = true := ch_r313_385_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_653_388_pl : PLift (testStep12 (checkBadZ 313 653) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_653_388 : testStep12 (checkBadZ 313 653) 52 6 = true := ch_z313_653_388_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_395_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 2 655 = true) := ⟨by decide +kernel⟩
theorem wg_wo_395 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 2 655 = true := wg_wo_395_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_400_pl : PLift (testOdd (walkGcdStep 630 313 653 3 1 42428090565 84573815040) 88 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_400 : testOdd (walkGcdStep 630 313 653 3 1 42428090565 84573815040) 88 661 = true := wg_wo_400_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_401_pl : PLift (testOdd (walkGcdStep 630 313 653 3 1 42428090565 84573815040) 33 837 = true) := ⟨by decide +kernel⟩
theorem wg_wo_401 : testOdd (walkGcdStep 630 313 653 3 1 42428090565 84573815040) 33 837 = true := wg_wo_401_pl.down
theorem wg_wc_402 : testOdd (walkGcdStep 630 313 653 3 1 42428090565 84573815040) 121 661 = true := testOdd_split_eq (by decide) (by decide) wg_wo_400 wg_wo_401
theorem wg_ew_399 : walkGcdRep 630 313 653 4 1 (659+2) 42428090565 84573815040 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_402
theorem wg_wh1_398 : (Nat.ble ((10^21-1)/659+1) 42428090565 || (walkGcdRep 630 313 653 4 1 (659+2)) 42428090565 84573815040) = true := or_right_true wg_ew_399
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wh2_403_pl : PLift (powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 653 4 1 (659+2)) 29 42428090565 84573815040 128142144 = true) := ⟨by decide +kernel⟩
theorem wg_wh2_403 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 653 4 1 (659+2)) 29 42428090565 84573815040 128142144 = true := wg_wh2_403_pl.down
theorem wg_wp659_397 : powLoop 659 ((10^21-1)/659+1) (walkGcdRep 630 313 653 4 1 (659+2)) 30 64382535 128142144 128142144 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wh1_398 wg_wh2_403
theorem wg_wo_396 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 1 659 = true := testOdd_one (or_right_true wg_wp659_397)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_404_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 6 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_404 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 6 661 = true := wg_wo_404_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_405_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 2 673 = true) := ⟨by decide +kernel⟩
theorem wg_wo_405 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 2 673 = true := wg_wo_405_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_406_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_406 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 3 677 = true := wg_wo_406_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_407_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_407 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 4 683 = true := wg_wo_407_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_408_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_408 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 5 691 = true := wg_wo_408_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_409_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 9 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_409 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 9 701 = true := wg_wo_409_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_410_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 7 719 = true) := ⟨by decide +kernel⟩
theorem wg_wo_410 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 7 719 = true := wg_wo_410_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_411_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 12 733 = true) := ⟨by decide +kernel⟩
theorem wg_wo_411 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 12 733 = true := wg_wo_411_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_412_pl : PLift (testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 36 757 = true) := ⟨by decide +kernel⟩
theorem wg_wo_412 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 36 757 = true := wg_wo_412_pl.down
theorem wg_wc_413 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 3 655 = true := testOdd_split_eq (by decide) (by decide) wg_wo_395 wg_wo_396
theorem wg_wc_414 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 9 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_413 wg_wo_404
theorem wg_wc_415 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 11 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_414 wg_wo_405
theorem wg_wc_416 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 14 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_415 wg_wo_406
theorem wg_wc_417 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 18 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_416 wg_wo_407
theorem wg_wc_418 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 23 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_417 wg_wo_408
theorem wg_wc_419 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 32 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_418 wg_wo_409
theorem wg_wc_420 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 39 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_419 wg_wo_410
theorem wg_wc_421 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 51 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_420 wg_wo_411
theorem wg_wc_422 : testOdd (walkGcdStep 630 313 653 4 2 64382535 128142144) 87 655 = true := testOdd_split_eq (by decide) (by decide) wg_wc_421 wg_wo_412
theorem pl_eb_394 : walkGcdRep 630 313 653 5 2 655 64382535 128142144 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_422
theorem pl_h1_393 : (Nat.ble 1000000000000000000000 64382535 || (walkGcdRep 630 313 653 5 2 655) 64382535 128142144) = true := or_right_true pl_eb_394
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_423_pl : PLift (powLoop 653 1000000000000000000000 (walkGcdRep 630 313 653 5 2 655) 29 64382535 128142144 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_423 : powLoop 653 1000000000000000000000 (walkGcdRep 630 313 653 5 2 655) 29 64382535 128142144 195936 = true := pl_h2_423_pl.down
theorem pl_eb_392 : powLoop 653 1000000000000000000000 (walkGcdRep 630 313 653 5 2 655) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_393 pl_h2_423
theorem pl_h1_391 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r653_z630 98595 195936) = true := or_right_true pl_eb_392
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_424_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r653_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_424 : powLoop 313 1000000000000000000000 scanW_t313_r653_z630 29 98595 195936 624 = true := pl_h2_424_pl.down
theorem ch_w313_653_630_390 : powLoop 313 1000000000000000000000 scanW_t313_r653_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_391 pl_h2_424
theorem ch_z313_653_389 : testStep12 (checkBadZ 313 653) 1 630 = true := testStep12_one (or_right_true ch_w313_653_630_390)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_653_425_pl : PLift (testStep12 (checkBadZ 313 653) 515 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_653_425 : testStep12 (checkBadZ 313 653) 515 642 = true := ch_z313_653_425_pl.down
theorem ch_zc_426 : testStep12 (checkBadZ 313 653) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_653_388 ch_z313_653_389
theorem ch_zc_427 : testStep12 (checkBadZ 313 653) 568 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_426 ch_z313_653_425
theorem ch_rh313_653_387 : checkHiR 313 653 = true := or_right_true ch_zc_427
theorem ch_r313_386 : testOdd (checkHiR 313) 1 653 = true := testOdd_one ch_rh313_653_387
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_428_pl : PLift (testOdd (checkHiR 313) 2 655 = true) := ⟨by decide +kernel⟩
theorem ch_r313_428 : testOdd (checkHiR 313) 2 655 = true := ch_r313_428_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_659_431_pl : PLift (testStep12 (checkBadZ 313 659) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_659_431 : testStep12 (checkBadZ 313 659) 52 6 = true := ch_z313_659_431_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_438_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 6 661 = true) := ⟨by decide +kernel⟩
theorem wg_wo_438 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 6 661 = true := wg_wo_438_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_439_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 2 673 = true) := ⟨by decide +kernel⟩
theorem wg_wo_439 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 2 673 = true := wg_wo_439_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_440_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_440 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 3 677 = true := wg_wo_440_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_441_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_441 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 4 683 = true := wg_wo_441_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_442_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_442 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 5 691 = true := wg_wo_442_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_443_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 9 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_443 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 9 701 = true := wg_wo_443_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_444_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 7 719 = true) := ⟨by decide +kernel⟩
theorem wg_wo_444 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 7 719 = true := wg_wo_444_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_445_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 12 733 = true) := ⟨by decide +kernel⟩
theorem wg_wo_445 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 12 733 = true := wg_wo_445_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_446_pl : PLift (testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 36 757 = true) := ⟨by decide +kernel⟩
theorem wg_wo_446 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 36 757 = true := wg_wo_446_pl.down
theorem wg_wc_447 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 8 661 = true := testOdd_split_eq (by decide) (by decide) wg_wo_438 wg_wo_439
theorem wg_wc_448 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 11 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_447 wg_wo_440
theorem wg_wc_449 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 15 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_448 wg_wo_441
theorem wg_wc_450 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 20 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_449 wg_wo_442
theorem wg_wc_451 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 29 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_450 wg_wo_443
theorem wg_wc_452 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 36 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_451 wg_wo_444
theorem wg_wc_453 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 48 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_452 wg_wo_445
theorem wg_wc_454 : testOdd (walkGcdStep 630 313 659 4 2 64974105 129317760) 84 661 = true := testOdd_split_eq (by decide) (by decide) wg_wc_453 wg_wo_446
theorem pl_eb_437 : walkGcdRep 630 313 659 5 2 661 64974105 129317760 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_454
theorem pl_h1_436 : (Nat.ble 1000000000000000000000 64974105 || (walkGcdRep 630 313 659 5 2 661) 64974105 129317760) = true := or_right_true pl_eb_437
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_455_pl : PLift (powLoop 659 1000000000000000000000 (walkGcdRep 630 313 659 5 2 661) 29 64974105 129317760 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_455 : powLoop 659 1000000000000000000000 (walkGcdRep 630 313 659 5 2 661) 29 64974105 129317760 195936 = true := pl_h2_455_pl.down
theorem pl_eb_435 : powLoop 659 1000000000000000000000 (walkGcdRep 630 313 659 5 2 661) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_436 pl_h2_455
theorem pl_h1_434 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r659_z630 98595 195936) = true := or_right_true pl_eb_435
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_456_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r659_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_456 : powLoop 313 1000000000000000000000 scanW_t313_r659_z630 29 98595 195936 624 = true := pl_h2_456_pl.down
theorem ch_w313_659_630_433 : powLoop 313 1000000000000000000000 scanW_t313_r659_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_434 pl_h2_456
theorem ch_z313_659_432 : testStep12 (checkBadZ 313 659) 1 630 = true := testStep12_one (or_right_true ch_w313_659_630_433)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_659_457_pl : PLift (testStep12 (checkBadZ 313 659) 519 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_659_457 : testStep12 (checkBadZ 313 659) 519 642 = true := ch_z313_659_457_pl.down
theorem ch_zc_458 : testStep12 (checkBadZ 313 659) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_659_431 ch_z313_659_432
theorem ch_zc_459 : testStep12 (checkBadZ 313 659) 572 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_458 ch_z313_659_457
theorem ch_rh313_659_430 : checkHiR 313 659 = true := or_right_true ch_zc_459
theorem ch_r313_429 : testOdd (checkHiR 313) 1 659 = true := testOdd_one ch_rh313_659_430
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_661_462_pl : PLift (testStep12 (checkBadZ 313 661) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_661_462 : testStep12 (checkBadZ 313 661) 52 6 = true := ch_z313_661_462_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_469_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 7 663 = true) := ⟨by decide +kernel⟩
theorem wg_wo_469 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 7 663 = true := wg_wo_469_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_470_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 3 677 = true) := ⟨by decide +kernel⟩
theorem wg_wo_470 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 3 677 = true := wg_wo_470_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_471_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_471 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 4 683 = true := wg_wo_471_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_472_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 5 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_472 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 5 691 = true := wg_wo_472_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_473_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 9 701 = true) := ⟨by decide +kernel⟩
theorem wg_wo_473 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 9 701 = true := wg_wo_473_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_474_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 10 719 = true) := ⟨by decide +kernel⟩
theorem wg_wo_474 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 10 719 = true := wg_wo_474_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_475_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 17 739 = true) := ⟨by decide +kernel⟩
theorem wg_wo_475 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 17 739 = true := wg_wo_475_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_476_pl : PLift (testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 26 773 = true) := ⟨by decide +kernel⟩
theorem wg_wo_476 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 26 773 = true := wg_wo_476_pl.down
theorem wg_wc_477 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 10 663 = true := testOdd_split_eq (by decide) (by decide) wg_wo_469 wg_wo_470
theorem wg_wc_478 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 14 663 = true := testOdd_split_eq (by decide) (by decide) wg_wc_477 wg_wo_471
theorem wg_wc_479 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 19 663 = true := testOdd_split_eq (by decide) (by decide) wg_wc_478 wg_wo_472
theorem wg_wc_480 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 28 663 = true := testOdd_split_eq (by decide) (by decide) wg_wc_479 wg_wo_473
theorem wg_wc_481 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 38 663 = true := testOdd_split_eq (by decide) (by decide) wg_wc_480 wg_wo_474
theorem wg_wc_482 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 55 663 = true := testOdd_split_eq (by decide) (by decide) wg_wc_481 wg_wo_475
theorem wg_wc_483 : testOdd (walkGcdStep 630 313 661 4 2 65171295 129709632) 81 663 = true := testOdd_split_eq (by decide) (by decide) wg_wc_482 wg_wo_476
theorem pl_eb_468 : walkGcdRep 630 313 661 5 2 663 65171295 129709632 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_483
theorem pl_h1_467 : (Nat.ble 1000000000000000000000 65171295 || (walkGcdRep 630 313 661 5 2 663) 65171295 129709632) = true := or_right_true pl_eb_468
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_484_pl : PLift (powLoop 661 1000000000000000000000 (walkGcdRep 630 313 661 5 2 663) 29 65171295 129709632 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_484 : powLoop 661 1000000000000000000000 (walkGcdRep 630 313 661 5 2 663) 29 65171295 129709632 195936 = true := pl_h2_484_pl.down
theorem pl_eb_466 : powLoop 661 1000000000000000000000 (walkGcdRep 630 313 661 5 2 663) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_467 pl_h2_484
theorem pl_h1_465 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r661_z630 98595 195936) = true := or_right_true pl_eb_466
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_485_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r661_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_485 : powLoop 313 1000000000000000000000 scanW_t313_r661_z630 29 98595 195936 624 = true := pl_h2_485_pl.down
theorem ch_w313_661_630_464 : powLoop 313 1000000000000000000000 scanW_t313_r661_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_465 pl_h2_485
theorem ch_z313_661_463 : testStep12 (checkBadZ 313 661) 1 630 = true := testStep12_one (or_right_true ch_w313_661_630_464)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_661_486_pl : PLift (testStep12 (checkBadZ 313 661) 521 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_661_486 : testStep12 (checkBadZ 313 661) 521 642 = true := ch_z313_661_486_pl.down
theorem ch_zc_487 : testStep12 (checkBadZ 313 661) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_661_462 ch_z313_661_463
theorem ch_zc_488 : testStep12 (checkBadZ 313 661) 574 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_487 ch_z313_661_486
theorem ch_rh313_661_461 : checkHiR 313 661 = true := or_right_true ch_zc_488
theorem ch_r313_460 : testOdd (checkHiR 313) 1 661 = true := testOdd_one ch_rh313_661_461
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_489_pl : PLift (testOdd (checkHiR 313) 5 663 = true) := ⟨by decide +kernel⟩
theorem ch_r313_489 : testOdd (checkHiR 313) 5 663 = true := ch_r313_489_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_673_492_pl : PLift (testStep12 (checkBadZ 313 673) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_673_492 : testStep12 (checkBadZ 313 673) 52 6 = true := ch_z313_673_492_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_499_pl : PLift (testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 4 675 = true) := ⟨by decide +kernel⟩
theorem wg_wo_499 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 4 675 = true := wg_wo_499_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_500_pl : PLift (testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 4 683 = true) := ⟨by decide +kernel⟩
theorem wg_wo_500 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 4 683 = true := wg_wo_500_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_501_pl : PLift (testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 7 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_501 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 7 691 = true := wg_wo_501_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_502_pl : PLift (testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 11 705 = true) := ⟨by decide +kernel⟩
theorem wg_wo_502 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 11 705 = true := wg_wo_502_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_503_pl : PLift (testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 12 727 = true) := ⟨by decide +kernel⟩
theorem wg_wo_503 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 12 727 = true := wg_wo_503_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_504_pl : PLift (testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 35 751 = true) := ⟨by decide +kernel⟩
theorem wg_wo_504 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 35 751 = true := wg_wo_504_pl.down
theorem wg_wc_505 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 8 675 = true := testOdd_split_eq (by decide) (by decide) wg_wo_499 wg_wo_500
theorem wg_wc_506 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 15 675 = true := testOdd_split_eq (by decide) (by decide) wg_wc_505 wg_wo_501
theorem wg_wc_507 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 26 675 = true := testOdd_split_eq (by decide) (by decide) wg_wc_506 wg_wo_502
theorem wg_wc_508 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 38 675 = true := testOdd_split_eq (by decide) (by decide) wg_wc_507 wg_wo_503
theorem wg_wc_509 : testOdd (walkGcdStep 630 313 673 4 2 66354435 132060864) 73 675 = true := testOdd_split_eq (by decide) (by decide) wg_wc_508 wg_wo_504
theorem pl_eb_498 : walkGcdRep 630 313 673 5 2 675 66354435 132060864 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_509
theorem pl_h1_497 : (Nat.ble 1000000000000000000000 66354435 || (walkGcdRep 630 313 673 5 2 675) 66354435 132060864) = true := or_right_true pl_eb_498
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_510_pl : PLift (powLoop 673 1000000000000000000000 (walkGcdRep 630 313 673 5 2 675) 29 66354435 132060864 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_510 : powLoop 673 1000000000000000000000 (walkGcdRep 630 313 673 5 2 675) 29 66354435 132060864 195936 = true := pl_h2_510_pl.down
theorem pl_eb_496 : powLoop 673 1000000000000000000000 (walkGcdRep 630 313 673 5 2 675) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_497 pl_h2_510
theorem pl_h1_495 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r673_z630 98595 195936) = true := or_right_true pl_eb_496
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_511_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r673_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_511 : powLoop 313 1000000000000000000000 scanW_t313_r673_z630 29 98595 195936 624 = true := pl_h2_511_pl.down
theorem ch_w313_673_630_494 : powLoop 313 1000000000000000000000 scanW_t313_r673_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_495 pl_h2_511
theorem ch_z313_673_493 : testStep12 (checkBadZ 313 673) 1 630 = true := testStep12_one (or_right_true ch_w313_673_630_494)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_673_512_pl : PLift (testStep12 (checkBadZ 313 673) 530 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_673_512 : testStep12 (checkBadZ 313 673) 530 642 = true := ch_z313_673_512_pl.down
theorem ch_zc_513 : testStep12 (checkBadZ 313 673) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_673_492 ch_z313_673_493
theorem ch_zc_514 : testStep12 (checkBadZ 313 673) 583 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_513 ch_z313_673_512
theorem ch_rh313_673_491 : checkHiR 313 673 = true := or_right_true ch_zc_514
theorem ch_r313_490 : testOdd (checkHiR 313) 1 673 = true := testOdd_one ch_rh313_673_491
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_515_pl : PLift (testOdd (checkHiR 313) 1 675 = true) := ⟨by decide +kernel⟩
theorem ch_r313_515 : testOdd (checkHiR 313) 1 675 = true := ch_r313_515_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_677_518_pl : PLift (testStep12 (checkBadZ 313 677) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_677_518 : testStep12 (checkBadZ 313 677) 52 6 = true := ch_z313_677_518_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_525_pl : PLift (testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 6 679 = true) := ⟨by decide +kernel⟩
theorem wg_wo_525 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 6 679 = true := wg_wo_525_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_526_pl : PLift (testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 9 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_526 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 9 691 = true := wg_wo_526_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_527_pl : PLift (testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 9 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_527 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 9 709 = true := wg_wo_527_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_528_pl : PLift (testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 12 727 = true) := ⟨by decide +kernel⟩
theorem wg_wo_528 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 12 727 = true := wg_wo_528_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_529_pl : PLift (testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 35 751 = true) := ⟨by decide +kernel⟩
theorem wg_wo_529 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 35 751 = true := wg_wo_529_pl.down
theorem wg_wc_530 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 15 679 = true := testOdd_split_eq (by decide) (by decide) wg_wo_525 wg_wo_526
theorem wg_wc_531 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 24 679 = true := testOdd_split_eq (by decide) (by decide) wg_wc_530 wg_wo_527
theorem wg_wc_532 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 36 679 = true := testOdd_split_eq (by decide) (by decide) wg_wc_531 wg_wo_528
theorem wg_wc_533 : testOdd (walkGcdStep 630 313 677 4 2 66748815 132844608) 71 679 = true := testOdd_split_eq (by decide) (by decide) wg_wc_532 wg_wo_529
theorem pl_eb_524 : walkGcdRep 630 313 677 5 2 679 66748815 132844608 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_533
theorem pl_h1_523 : (Nat.ble 1000000000000000000000 66748815 || (walkGcdRep 630 313 677 5 2 679) 66748815 132844608) = true := or_right_true pl_eb_524
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_534_pl : PLift (powLoop 677 1000000000000000000000 (walkGcdRep 630 313 677 5 2 679) 29 66748815 132844608 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_534 : powLoop 677 1000000000000000000000 (walkGcdRep 630 313 677 5 2 679) 29 66748815 132844608 195936 = true := pl_h2_534_pl.down
theorem pl_eb_522 : powLoop 677 1000000000000000000000 (walkGcdRep 630 313 677 5 2 679) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_523 pl_h2_534
theorem pl_h1_521 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r677_z630 98595 195936) = true := or_right_true pl_eb_522
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_535_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r677_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_535 : powLoop 313 1000000000000000000000 scanW_t313_r677_z630 29 98595 195936 624 = true := pl_h2_535_pl.down
theorem ch_w313_677_630_520 : powLoop 313 1000000000000000000000 scanW_t313_r677_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_521 pl_h2_535
theorem ch_z313_677_519 : testStep12 (checkBadZ 313 677) 1 630 = true := testStep12_one (or_right_true ch_w313_677_630_520)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_677_536_pl : PLift (testStep12 (checkBadZ 313 677) 533 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_677_536 : testStep12 (checkBadZ 313 677) 533 642 = true := ch_z313_677_536_pl.down
theorem ch_zc_537 : testStep12 (checkBadZ 313 677) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_677_518 ch_z313_677_519
theorem ch_zc_538 : testStep12 (checkBadZ 313 677) 586 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_537 ch_z313_677_536
theorem ch_rh313_677_517 : checkHiR 313 677 = true := or_right_true ch_zc_538
theorem ch_r313_516 : testOdd (checkHiR 313) 1 677 = true := testOdd_one ch_rh313_677_517
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_539_pl : PLift (testOdd (checkHiR 313) 2 679 = true) := ⟨by decide +kernel⟩
theorem ch_r313_539 : testOdd (checkHiR 313) 2 679 = true := ch_r313_539_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_683_542_pl : PLift (testStep12 (checkBadZ 313 683) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_683_542 : testStep12 (checkBadZ 313 683) 52 6 = true := ch_z313_683_542_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_549_pl : PLift (testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 12 685 = true) := ⟨by decide +kernel⟩
theorem wg_wo_549 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 12 685 = true := wg_wo_549_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_550_pl : PLift (testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 12 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_550 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 12 709 = true := wg_wo_550_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_551_pl : PLift (testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 20 733 = true) := ⟨by decide +kernel⟩
theorem wg_wo_551 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 20 733 = true := wg_wo_551_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_552_pl : PLift (testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 22 773 = true) := ⟨by decide +kernel⟩
theorem wg_wo_552 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 22 773 = true := wg_wo_552_pl.down
theorem wg_wc_553 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 24 685 = true := testOdd_split_eq (by decide) (by decide) wg_wo_549 wg_wo_550
theorem wg_wc_554 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 44 685 = true := testOdd_split_eq (by decide) (by decide) wg_wc_553 wg_wo_551
theorem wg_wc_555 : testOdd (walkGcdStep 630 313 683 4 2 67340385 134020224) 66 685 = true := testOdd_split_eq (by decide) (by decide) wg_wc_554 wg_wo_552
theorem pl_eb_548 : walkGcdRep 630 313 683 5 2 685 67340385 134020224 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_555
theorem pl_h1_547 : (Nat.ble 1000000000000000000000 67340385 || (walkGcdRep 630 313 683 5 2 685) 67340385 134020224) = true := or_right_true pl_eb_548
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_556_pl : PLift (powLoop 683 1000000000000000000000 (walkGcdRep 630 313 683 5 2 685) 29 67340385 134020224 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_556 : powLoop 683 1000000000000000000000 (walkGcdRep 630 313 683 5 2 685) 29 67340385 134020224 195936 = true := pl_h2_556_pl.down
theorem pl_eb_546 : powLoop 683 1000000000000000000000 (walkGcdRep 630 313 683 5 2 685) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_547 pl_h2_556
theorem pl_h1_545 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r683_z630 98595 195936) = true := or_right_true pl_eb_546
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_557_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r683_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_557 : powLoop 313 1000000000000000000000 scanW_t313_r683_z630 29 98595 195936 624 = true := pl_h2_557_pl.down
theorem ch_w313_683_630_544 : powLoop 313 1000000000000000000000 scanW_t313_r683_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_545 pl_h2_557
theorem ch_z313_683_543 : testStep12 (checkBadZ 313 683) 1 630 = true := testStep12_one (or_right_true ch_w313_683_630_544)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_683_558_pl : PLift (testStep12 (checkBadZ 313 683) 537 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_683_558 : testStep12 (checkBadZ 313 683) 537 642 = true := ch_z313_683_558_pl.down
theorem ch_zc_559 : testStep12 (checkBadZ 313 683) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_683_542 ch_z313_683_543
theorem ch_zc_560 : testStep12 (checkBadZ 313 683) 590 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_559 ch_z313_683_558
theorem ch_rh313_683_541 : checkHiR 313 683 = true := or_right_true ch_zc_560
theorem ch_r313_540 : testOdd (checkHiR 313) 1 683 = true := testOdd_one ch_rh313_683_541
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_561_pl : PLift (testOdd (checkHiR 313) 3 685 = true) := ⟨by decide +kernel⟩
theorem ch_r313_561 : testOdd (checkHiR 313) 3 685 = true := ch_r313_561_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_691_564_pl : PLift (testStep12 (checkBadZ 313 691) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_691_564 : testStep12 (checkBadZ 313 691) 52 6 = true := ch_z313_691_564_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_571_pl : PLift (testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 13 693 = true) := ⟨by decide +kernel⟩
theorem wg_wo_571 : testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 13 693 = true := wg_wo_571_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_572_pl : PLift (testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 12 719 = true) := ⟨by decide +kernel⟩
theorem wg_wo_572 : testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 12 719 = true := wg_wo_572_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_573_pl : PLift (testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 37 743 = true) := ⟨by decide +kernel⟩
theorem wg_wo_573 : testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 37 743 = true := wg_wo_573_pl.down
theorem wg_wc_574 : testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 25 693 = true := testOdd_split_eq (by decide) (by decide) wg_wo_571 wg_wo_572
theorem wg_wc_575 : testOdd (walkGcdStep 630 313 691 4 2 68129145 135587712) 62 693 = true := testOdd_split_eq (by decide) (by decide) wg_wc_574 wg_wo_573
theorem pl_eb_570 : walkGcdRep 630 313 691 5 2 693 68129145 135587712 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_575
theorem pl_h1_569 : (Nat.ble 1000000000000000000000 68129145 || (walkGcdRep 630 313 691 5 2 693) 68129145 135587712) = true := or_right_true pl_eb_570
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_576_pl : PLift (powLoop 691 1000000000000000000000 (walkGcdRep 630 313 691 5 2 693) 29 68129145 135587712 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_576 : powLoop 691 1000000000000000000000 (walkGcdRep 630 313 691 5 2 693) 29 68129145 135587712 195936 = true := pl_h2_576_pl.down
theorem pl_eb_568 : powLoop 691 1000000000000000000000 (walkGcdRep 630 313 691 5 2 693) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_569 pl_h2_576
theorem pl_h1_567 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r691_z630 98595 195936) = true := or_right_true pl_eb_568
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_577_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r691_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_577 : powLoop 313 1000000000000000000000 scanW_t313_r691_z630 29 98595 195936 624 = true := pl_h2_577_pl.down
theorem ch_w313_691_630_566 : powLoop 313 1000000000000000000000 scanW_t313_r691_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_567 pl_h2_577
theorem ch_z313_691_565 : testStep12 (checkBadZ 313 691) 1 630 = true := testStep12_one (or_right_true ch_w313_691_630_566)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_691_578_pl : PLift (testStep12 (checkBadZ 313 691) 543 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_691_578 : testStep12 (checkBadZ 313 691) 543 642 = true := ch_z313_691_578_pl.down
theorem ch_zc_579 : testStep12 (checkBadZ 313 691) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_691_564 ch_z313_691_565
theorem ch_zc_580 : testStep12 (checkBadZ 313 691) 596 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_579 ch_z313_691_578
theorem ch_rh313_691_563 : checkHiR 313 691 = true := or_right_true ch_zc_580
theorem ch_r313_562 : testOdd (checkHiR 313) 1 691 = true := testOdd_one ch_rh313_691_563
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_581_pl : PLift (testOdd (checkHiR 313) 4 693 = true) := ⟨by decide +kernel⟩
theorem ch_r313_581 : testOdd (checkHiR 313) 4 693 = true := ch_r313_581_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_701_584_pl : PLift (testStep12 (checkBadZ 313 701) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_701_584 : testStep12 (checkBadZ 313 701) 52 6 = true := ch_z313_701_584_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_591_pl : PLift (testOdd (walkGcdStep 630 313 701 4 2 69115095 137547072) 15 703 = true) := ⟨by decide +kernel⟩
theorem wg_wo_591 : testOdd (walkGcdStep 630 313 701 4 2 69115095 137547072) 15 703 = true := wg_wo_591_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_592_pl : PLift (testOdd (walkGcdStep 630 313 701 4 2 69115095 137547072) 40 733 = true) := ⟨by decide +kernel⟩
theorem wg_wo_592 : testOdd (walkGcdStep 630 313 701 4 2 69115095 137547072) 40 733 = true := wg_wo_592_pl.down
theorem wg_wc_593 : testOdd (walkGcdStep 630 313 701 4 2 69115095 137547072) 55 703 = true := testOdd_split_eq (by decide) (by decide) wg_wo_591 wg_wo_592
theorem pl_eb_590 : walkGcdRep 630 313 701 5 2 703 69115095 137547072 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_593
theorem pl_h1_589 : (Nat.ble 1000000000000000000000 69115095 || (walkGcdRep 630 313 701 5 2 703) 69115095 137547072) = true := or_right_true pl_eb_590
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_594_pl : PLift (powLoop 701 1000000000000000000000 (walkGcdRep 630 313 701 5 2 703) 29 69115095 137547072 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_594 : powLoop 701 1000000000000000000000 (walkGcdRep 630 313 701 5 2 703) 29 69115095 137547072 195936 = true := pl_h2_594_pl.down
theorem pl_eb_588 : powLoop 701 1000000000000000000000 (walkGcdRep 630 313 701 5 2 703) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_589 pl_h2_594
theorem pl_h1_587 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r701_z630 98595 195936) = true := or_right_true pl_eb_588
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_595_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r701_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_595 : powLoop 313 1000000000000000000000 scanW_t313_r701_z630 29 98595 195936 624 = true := pl_h2_595_pl.down
theorem ch_w313_701_630_586 : powLoop 313 1000000000000000000000 scanW_t313_r701_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_587 pl_h2_595
theorem ch_z313_701_585 : testStep12 (checkBadZ 313 701) 1 630 = true := testStep12_one (or_right_true ch_w313_701_630_586)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_701_596_pl : PLift (testStep12 (checkBadZ 313 701) 551 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_701_596 : testStep12 (checkBadZ 313 701) 551 642 = true := ch_z313_701_596_pl.down
theorem ch_zc_597 : testStep12 (checkBadZ 313 701) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_701_584 ch_z313_701_585
theorem ch_zc_598 : testStep12 (checkBadZ 313 701) 604 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_597 ch_z313_701_596
theorem ch_rh313_701_583 : checkHiR 313 701 = true := or_right_true ch_zc_598
theorem ch_r313_582 : testOdd (checkHiR 313) 1 701 = true := testOdd_one ch_rh313_701_583
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_599_pl : PLift (testOdd (checkHiR 313) 3 703 = true) := ⟨by decide +kernel⟩
theorem ch_r313_599 : testOdd (checkHiR 313) 3 703 = true := ch_r313_599_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_709_602_pl : PLift (testStep12 (checkBadZ 313 709) 52 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_709_602 : testStep12 (checkBadZ 313 709) 52 6 = true := ch_z313_709_602_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_609_pl : PLift (testOdd (walkGcdStep 630 313 709 4 2 69903855 139114560) 20 711 = true) := ⟨by decide +kernel⟩
theorem wg_wo_609 : testOdd (walkGcdStep 630 313 709 4 2 69903855 139114560) 20 711 = true := wg_wo_609_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_610_pl : PLift (testOdd (walkGcdStep 630 313 709 4 2 69903855 139114560) 29 751 = true) := ⟨by decide +kernel⟩
theorem wg_wo_610 : testOdd (walkGcdStep 630 313 709 4 2 69903855 139114560) 29 751 = true := wg_wo_610_pl.down
theorem wg_wc_611 : testOdd (walkGcdStep 630 313 709 4 2 69903855 139114560) 49 711 = true := testOdd_split_eq (by decide) (by decide) wg_wo_609 wg_wo_610
theorem pl_eb_608 : walkGcdRep 630 313 709 5 2 711 69903855 139114560 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_611
theorem pl_h1_607 : (Nat.ble 1000000000000000000000 69903855 || (walkGcdRep 630 313 709 5 2 711) 69903855 139114560) = true := or_right_true pl_eb_608
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_612_pl : PLift (powLoop 709 1000000000000000000000 (walkGcdRep 630 313 709 5 2 711) 29 69903855 139114560 195936 = true) := ⟨by decide +kernel⟩
theorem pl_h2_612 : powLoop 709 1000000000000000000000 (walkGcdRep 630 313 709 5 2 711) 29 69903855 139114560 195936 = true := pl_h2_612_pl.down
theorem pl_eb_606 : powLoop 709 1000000000000000000000 (walkGcdRep 630 313 709 5 2 711) 30 98595 195936 195936 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_607 pl_h2_612
theorem pl_h1_605 : (Nat.ble 1000000000000000000000 98595 || scanW_t313_r709_z630 98595 195936) = true := or_right_true pl_eb_606
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_613_pl : PLift (powLoop 313 1000000000000000000000 scanW_t313_r709_z630 29 98595 195936 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_613 : powLoop 313 1000000000000000000000 scanW_t313_r709_z630 29 98595 195936 624 = true := pl_h2_613_pl.down
theorem ch_w313_709_630_604 : powLoop 313 1000000000000000000000 scanW_t313_r709_z630 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_605 pl_h2_613
theorem ch_z313_709_603 : testStep12 (checkBadZ 313 709) 1 630 = true := testStep12_one (or_right_true ch_w313_709_630_604)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_709_614_pl : PLift (testStep12 (checkBadZ 313 709) 557 642 = true) := ⟨by decide +kernel⟩
theorem ch_z313_709_614 : testStep12 (checkBadZ 313 709) 557 642 = true := ch_z313_709_614_pl.down
theorem ch_zc_615 : testStep12 (checkBadZ 313 709) 53 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_709_602 ch_z313_709_603
theorem ch_zc_616 : testStep12 (checkBadZ 313 709) 610 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_615 ch_z313_709_614
theorem ch_rh313_709_601 : checkHiR 313 709 = true := or_right_true ch_zc_616
theorem ch_r313_600 : testOdd (checkHiR 313) 1 709 = true := testOdd_one ch_rh313_709_601
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_617_pl : PLift (testOdd (checkHiR 313) 4 711 = true) := ⟨by decide +kernel⟩
theorem ch_r313_617 : testOdd (checkHiR 313) 4 711 = true := ch_r313_617_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_719_620_pl : PLift (testStep12 (checkBadZ 313 719) 290 6 = true) := ⟨by decide +kernel⟩
theorem ch_z313_719_620 : testStep12 (checkBadZ 313 719) 290 6 = true := ch_z313_719_620_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z313_719_621_pl : PLift (testStep12 (checkBadZ 313 719) 327 3486 = true) := ⟨by decide +kernel⟩
theorem ch_z313_719_621 : testStep12 (checkBadZ 313 719) 327 3486 = true := ch_z313_719_621_pl.down
theorem ch_zc_622 : testStep12 (checkBadZ 313 719) 617 6 = true := testStep12_split_eq (by decide) (by decide) ch_z313_719_620 ch_z313_719_621
theorem ch_rh313_719_619 : checkHiR 313 719 = true := or_right_true ch_zc_622
theorem ch_r313_618 : testOdd (checkHiR 313) 1 719 = true := testOdd_one ch_rh313_719_619
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_623_pl : PLift (testOdd (checkHiR 313) 6 721 = true) := ⟨by decide +kernel⟩
theorem ch_r313_623 : testOdd (checkHiR 313) 6 721 = true := ch_r313_623_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_624_pl : PLift (testOdd (checkHiR 313) 3 733 = true) := ⟨by decide +kernel⟩
theorem ch_r313_624 : testOdd (checkHiR 313) 3 733 = true := ch_r313_624_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_625_pl : PLift (testOdd (checkHiR 313) 2 739 = true) := ⟨by decide +kernel⟩
theorem ch_r313_625 : testOdd (checkHiR 313) 2 739 = true := ch_r313_625_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_626_pl : PLift (testOdd (checkHiR 313) 7 743 = true) := ⟨by decide +kernel⟩
theorem ch_r313_626 : testOdd (checkHiR 313) 7 743 = true := ch_r313_626_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_627_pl : PLift (testOdd (checkHiR 313) 8 757 = true) := ⟨by decide +kernel⟩
theorem ch_r313_627 : testOdd (checkHiR 313) 8 757 = true := ch_r313_627_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r313_628_pl : PLift (testOdd (checkHiR 313) 9 773 = true) := ⟨by decide +kernel⟩
theorem ch_r313_628 : testOdd (checkHiR 313) 9 773 = true := ch_r313_628_pl.down
theorem ch_rc_629 : testOdd (checkHiR 313) 41 315 = true := testOdd_split_eq (by decide) (by decide) ch_r313_60 ch_r313_61
theorem ch_rc_630 : testOdd (checkHiR 313) 58 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_629 ch_r313_62
theorem ch_rc_631 : testOdd (checkHiR 313) 71 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_630 ch_r313_63
theorem ch_rc_632 : testOdd (checkHiR 313) 86 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_631 ch_r313_64
theorem ch_rc_633 : testOdd (checkHiR 313) 97 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_632 ch_r313_65
theorem ch_rc_634 : testOdd (checkHiR 313) 116 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_633 ch_r313_66
theorem ch_rc_635 : testOdd (checkHiR 313) 128 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_634 ch_r313_67
theorem ch_rc_636 : testOdd (checkHiR 313) 142 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_635 ch_r313_68
theorem ch_rc_637 : testOdd (checkHiR 313) 151 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_636 ch_r313_69
theorem ch_rc_638 : testOdd (checkHiR 313) 158 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_637 ch_r313_70
theorem ch_rc_639 : testOdd (checkHiR 313) 159 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_638 ch_r313_71
theorem ch_rc_640 : testOdd (checkHiR 313) 163 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_639 ch_r313_166
theorem ch_rc_641 : testOdd (checkHiR 313) 164 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_640 ch_r313_167
theorem ch_rc_642 : testOdd (checkHiR 313) 165 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_641 ch_r313_249
theorem ch_rc_643 : testOdd (checkHiR 313) 166 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_642 ch_r313_322
theorem ch_rc_644 : testOdd (checkHiR 313) 167 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_643 ch_r313_323
theorem ch_rc_645 : testOdd (checkHiR 313) 169 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_644 ch_r313_385
theorem ch_rc_646 : testOdd (checkHiR 313) 170 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_645 ch_r313_386
theorem ch_rc_647 : testOdd (checkHiR 313) 172 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_646 ch_r313_428
theorem ch_rc_648 : testOdd (checkHiR 313) 173 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_647 ch_r313_429
theorem ch_rc_649 : testOdd (checkHiR 313) 174 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_648 ch_r313_460
theorem ch_rc_650 : testOdd (checkHiR 313) 179 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_649 ch_r313_489
theorem ch_rc_651 : testOdd (checkHiR 313) 180 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_650 ch_r313_490
theorem ch_rc_652 : testOdd (checkHiR 313) 181 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_651 ch_r313_515
theorem ch_rc_653 : testOdd (checkHiR 313) 182 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_652 ch_r313_516
theorem ch_rc_654 : testOdd (checkHiR 313) 184 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_653 ch_r313_539
theorem ch_rc_655 : testOdd (checkHiR 313) 185 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_654 ch_r313_540
theorem ch_rc_656 : testOdd (checkHiR 313) 188 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_655 ch_r313_561
theorem ch_rc_657 : testOdd (checkHiR 313) 189 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_656 ch_r313_562
theorem ch_rc_658 : testOdd (checkHiR 313) 193 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_657 ch_r313_581
theorem ch_rc_659 : testOdd (checkHiR 313) 194 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_658 ch_r313_582
theorem ch_rc_660 : testOdd (checkHiR 313) 197 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_659 ch_r313_599
theorem ch_rc_661 : testOdd (checkHiR 313) 198 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_660 ch_r313_600
theorem ch_rc_662 : testOdd (checkHiR 313) 202 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_661 ch_r313_617
theorem ch_rc_663 : testOdd (checkHiR 313) 203 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_662 ch_r313_618
theorem ch_rc_664 : testOdd (checkHiR 313) 209 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_663 ch_r313_623
theorem ch_rc_665 : testOdd (checkHiR 313) 212 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_664 ch_r313_624
theorem ch_rc_666 : testOdd (checkHiR 313) 214 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_665 ch_r313_625
theorem ch_rc_667 : testOdd (checkHiR 313) 221 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_666 ch_r313_626
theorem ch_rc_668 : testOdd (checkHiR 313) 229 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_667 ch_r313_627
theorem ch_rc_669 : testOdd (checkHiR 313) 238 315 = true := testOdd_split_eq (by decide) (by decide) ch_rc_668 ch_r313_628
theorem cert_walk_t313 : checkHiT 313 790 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_669

private theorem prime_t311 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 311 < r) (hr_lt : r < 795)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 311 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 311 ^ e * r ^ f * number ys) < 624 * powerSum 311 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 311 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 311 e * powerSum r f * divisorSum ys - 2 * (315 * 311 ^ e * r ^ f * number ys)) ≤ 315 * 311 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 311 e * powerSum r f * divisorSum ys - 2 * (315 * 311 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 311 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 311 e * powerSum r f * divisorSum ys - 2 * (315 * 311 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t311 cert_walk_t311

private theorem prime_t313 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 313 < r) (hr_lt : r < 790)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 313 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 313 ^ e * r ^ f * number ys) < 624 * powerSum 313 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 313 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 313 e * powerSum r f * divisorSum ys - 2 * (315 * 313 ^ e * r ^ f * number ys)) ≤ 315 * 313 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 313 e * powerSum r f * divisorSum ys - 2 * (315 * 313 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 313 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 313 e * powerSum r f * divisorSum ys - 2 * (315 * 313 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t313 cert_walk_t313

private def hiPrimes : List ℕ := [311, 313]

private def hchk_hiPrimes_pl : PLift (testRange 311 314 (fun x => !(rough x) || !(decide x.Prime) || hiPrimes.contains x) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (h7b : 7 ∣ b) (hgt307 : ∀ p ∈ b.primeFactors, 7 < p → 307 < p) (hex : ∃ p ∈ b.primeFactors, 7 < p ∧ p ≤ 313)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q) (hgt4 : ¬ (b * q).primeFactors.card ≤ 4) :
    ∃ s ⊆ (b * q).properDivisors, ∑ d ∈ s, d = (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) := by

  let n := b * q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
  have q5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  have q7 : 7 < q := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, bp⟩)
  obtain ⟨xs, coords, five⟩ := primeCoordinates_three odd three_n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega), np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; omega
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
  have single : LastSingle xs := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) five (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 5 ≤ xs.length := by
    have h := primeCoordinates_length n; rw [coords, List.length_cons] at h
    dsimp only [n] at h
    have hge6 : 5 + 1 ≤ xs.length + 1 := by omega
    exact Nat.le_of_add_le_add_right hge6
  have hn3 : n.factorization 3 = 2 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simpa [q3.ne, q3.ne'] using hv3
  obtain _ | ⟨⟨p5, v5⟩, xs1⟩ := xs
  · simp at len
  have hp5_eq : p5 = 5 := by
    have h5mem : (5, n.factorization 5) ∈ (p5, v5) :: xs1 := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p5 < 5 := (List.pairwise_cons.mp sorted).1 _ h
      have := tail.1; omega
  subst hp5_eq
  have hv5_pos : 1 ≤ v5 := tail.2.2.2.2.1
  have sorted1 : xs1.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted).2
  have tail1_7 : TailFits 7 xs1 := tail.2.2.2.2.2
  have len1 : 4 ≤ xs1.length := by simp only [List.length_cons] at len; omega
  have single1 : LastSingle xs1 := by
    cases xs1 with
    | nil => simp at len1
    | cons _ _ => exact single
  obtain _ | ⟨⟨p7, v7⟩, xs2⟩ := xs1
  · simp at len1
  have hp7_eq : p7 = 7 := by
    have h7mem : (7, n.factorization 7) ∈ (p7, v7) :: xs2 := by
      have h : (7, n.factorization 7) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h7b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact h
    rcases List.mem_cons.mp h7mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p7 < 7 := (List.pairwise_cons.mp sorted1).1 _ h
      have := tail1_7.1; omega
  subst hp7_eq
  have hv7_pos : 1 ≤ v7 := tail1_7.2.2.2.2.1
  have sorted2 : xs2.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted1).2
  have tail2_9 : TailFits 9 xs2 := tail1_7.2.2.2.2.2
  have len2 : 3 ≤ xs2.length := by simp only [List.length_cons] at len1; omega
  have single2 : LastSingle xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons _ _ => exact single1
  have hn_prod : n = 9 * 5 ^ v5 * 7 ^ v7 * number xs2 := by
    have h := primeCoordinates_prod (n := n) np.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, hn3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * (7 ^ v7 * number xs2)) = 9 * 5 ^ v5 * 7 ^ v7 * number xs2 by ring]
  have hxs2_gt1 : 1 < number xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons x rest =>
      rw [number_cons]
      have h1 : 1 < x.1 ^ x.2 := by
        have hx9 : 9 ≤ x.1 := tail2_9.1
        have hxe : 1 ≤ x.2 := tail2_9.2.2.2.2.1
        exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) x.1)
      exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (tail_pos tail2_9.2.2.2.2.2))
  have hv5_eq1 : v5 = 1 := by
    by_contra! hne1
    have hv5_2 : 2 ≤ v5 := by omega
    have hdvd : 1575 ∣ n := by
      rw [hn_prod]
      have h5d : 25 ∣ 5 ^ v5 := by rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact pow_dvd_pow 5 hv5_2
      have h7d : 7 ∣ 7 ^ v7 := by rw [show (7 : ℕ) = 7 ^ 1 by decide]; exact pow_dvd_pow 7 hv7_pos
      have h1 : 9 * 25 * 7 ∣ 9 * 5 ^ v5 * 7 ^ v7 := mul_dvd_mul (mul_dvd_mul_left 9 h5d) h7d
      exact dvd_mul_of_dvd_left h1 _
    have hlt : 1575 < n := by
      rw [hn_prod]
      have h5le : 25 ≤ 5 ^ v5 := by rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) hv5_2
      have h7le : 7 ≤ 7 ^ v7 := Nat.le_self_pow (by omega) 7
      have h1 : 1575 ≤ 9 * 5 ^ v5 * 7 ^ v7 := by
        calc 1575 = 9 * 25 * 7 := by decide
          _ ≤ 9 * 5 ^ v5 * 7 ^ v7 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5le) h7le
      exact lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by omega) hxs2_gt1)
    have hdef := primitive 1575 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    have hpc : PrimeCoordinates [(3, 2), (5, 2), (7, 1)] := by
      refine ⟨fun x hx => ?_, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [show (1575 : ℕ) = number [(3, 2), (5, 2), (7, 1)] by decide] at hdef
    have hlt_d := (deficient_iff_divisorSum_lt hpc).mp hdef
    exact (by decide : ¬ divisorSum [(3, 2), (5, 2), (7, 1)] < 2 * number [(3, 2), (5, 2), (7, 1)]) hlt_d
  subst hv5_eq1
  have hv7_eq1 : v7 = 1 := by
    by_contra! hne1
    have hv7_2 : 2 ≤ v7 := by omega
    have hdvd : 2205 ∣ n := by
      rw [hn_prod]
      have h7d : 49 ∣ 7 ^ v7 := by rw [show (49 : ℕ) = 7 ^ 2 by decide]; exact pow_dvd_pow 7 hv7_2
      have h1 : 45 * 49 ∣ 9 * 5 ^ 1 * 7 ^ v7 := mul_dvd_mul (by decide : 45 ∣ 9 * 5 ^ 1) h7d
      exact dvd_mul_of_dvd_left h1 _
    have hlt : 2205 < n := by
      rw [hn_prod]
      have h7le : 49 ≤ 7 ^ v7 := by rw [show (49 : ℕ) = 7 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) hv7_2
      have h1 : 2205 ≤ 9 * 5 ^ 1 * 7 ^ v7 := by
        calc 2205 = 45 * 49 := by decide
          _ ≤ 9 * 5 ^ 1 * 7 ^ v7 := Nat.mul_le_mul (by decide) h7le
      exact lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by omega) hxs2_gt1)
    have hdef := primitive 2205 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    have hpc : PrimeCoordinates [(3, 2), (5, 1), (7, 2)] := by
      refine ⟨fun x hx => ?_, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [show (2205 : ℕ) = number [(3, 2), (5, 1), (7, 2)] by decide] at hdef
    have hlt_d := (deficient_iff_divisorSum_lt hpc).mp hdef
    exact (by decide : ¬ divisorSum [(3, 2), (5, 1), (7, 2)] < 2 * number [(3, 2), (5, 1), (7, 2)]) hlt_d
  subst hv7_eq1
  obtain _ | ⟨⟨t, e⟩, xs3⟩ := xs2
  · simp at len2
  have ht_pr : t.Prime := tail2_9.2.2.1
  have he_pos : 1 ≤ e := tail2_9.2.2.2.2.1
  have tail3 : TailFits (t + 2) xs3 := tail2_9.2.2.2.2.2
  have len3 : 2 ≤ xs3.length := by simp only [List.length_cons] at len2; omega
  have hxs3_ne : xs3 ≠ [] := by intro h; rw [h] at len3; simp at len3
  have single3 : LastSingle xs3 := by
    cases xs3 with
    | nil => exact absurd rfl hxs3_ne
    | cons _ _ => exact single2
  have ht_ge107 : 107 ≤ t := by
    have ht_gt7 : 7 < t := by have := tail2_9.1; omega
    have hpc315t : PrimeCoordinates [(3, 2), (5, 1), (7, 1), (t, 1)] := by
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Nat.prime_three
        · exact Nat.prime_five
        · decide
        · exact ht_pr
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun _ hy => False.elim hy⟩
        · rcases hy with rfl | rfl | rfl <;> dsimp only <;> omega
        · rcases hy with rfl | rfl <;> dsimp only <;> omega
        · rcases hy with rfl; dsimp only; omega
    have hdvd : 315 * t ∣ n := by
      rw [hn_prod, number_cons]
      have hte : t ∣ t ^ e := dvd_pow_self t (by omega)
      have h1 : 9 * 5 ^ 1 * 7 ^ 1 * t ∣ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := mul_dvd_mul_left _ hte
      have h2 : 315 * t = 9 * 5 ^ 1 * 7 ^ 1 * t := by ring
      rw [h2]; exact dvd_mul_of_dvd_left h1 _ |>.trans (by rw [mul_assoc])
    have hlt : 315 * t < n := by
      rw [hn_prod, number_cons]
      have hte : t ≤ t ^ e := Nat.le_self_pow (by omega) t
      have hxs3_gt1 : 1 < number xs3 := by
        cases xs3 with
        | nil => exact absurd rfl hxs3_ne
        | cons x rest =>
          rw [number_cons]
          have h1 : 1 < x.1 ^ x.2 := lt_of_lt_of_le (by have := tail3.1; omega) (Nat.le_self_pow (by have := tail3.2.2.2.2.1; omega) x.1)
          exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (tail_pos tail3.2.2.2.2.2))
      have h1 : 315 * t ≤ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := by
        calc 315 * t = 9 * 5 ^ 1 * 7 ^ 1 * t := by ring
          _ ≤ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := Nat.mul_le_mul_left _ hte
      have hpos : 0 < 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := by have := ht_pr.pos; positivity
      calc 315 * t ≤ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := h1
        _ < 9 * 5 ^ 1 * 7 ^ 1 * t ^ e * number xs3 := lt_mul_of_one_lt_right hpos hxs3_gt1
        _ = 9 * 5 ^ 1 * 7 ^ 1 * (t ^ e * number xs3) := by ring
    have hdef := primitive (315 * t) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    have hnum_eq : number [(3, 2), (5, 1), (7, 1), (t, 1)] = 315 * t := by
      simp only [number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    rw [← hnum_eq] at hdef
    have hlt_d := (deficient_iff_divisorSum_lt hpc315t).mp hdef
    have hds_eq : divisorSum [(3, 2), (5, 1), (7, 1), (t, 1)] = 624 * (t + 1) := by
      simp only [divisorSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        powerSum, Nat.zero_add, pow_one]
      ring
    rw [hds_eq, hnum_eq] at hlt_d
    have ht_not105 : t ≠ 105 := fun h => by subst h; exact absurd ht_pr (by norm_num)
    obtain ⟨kt, hkt⟩ := tail2_9.2.2.2.1
    omega
  have tail2 : TailFits 107 ((t, e) :: xs3) := ⟨ht_ge107, by omega, tail2_9.2.2⟩
  obtain ⟨ne, sig, half⟩ := cofactor_facts_315 bound odd abundant primitive hn3 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have hE_mod12 : ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) % 12 = 6 := by
    have h4s : 4 ∣ ∑ d ∈ (b * q).divisors, d := by rw [sig]; exact dvd_mul_of_dvd_left (by decide : 4 ∣ 624) _
    have h3s : 3 ∣ ∑ d ∈ (b * q).divisors, d := by rw [sig]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 624) _
    obtain ⟨k4, hk4⟩ := h4s
    obtain ⟨k3, hk3⟩ := h3s
    obtain ⟨ko, hko⟩ := odd
    obtain ⟨k3n, hk3n⟩ := three_n
    omega
  have hge7 : 3 ≤ xs3.length := by
    have hn11 : ¬ 11 ∣ b * q := by
      intro hd
      have hmem : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.fst h) (by simp)
          · rcases List.mem_cons.mp h with h | h
            · have := congrArg Prod.fst h; dsimp only at this; omega
            · have := (List.pairwise_cons.mp sorted2).1 _ h; dsimp only at this; omega
    have hn17 : ¬ 17 ∣ b * q := by
      intro hd
      have hmem : (17, n.factorization 17) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.fst h) (by simp)
          · rcases List.mem_cons.mp h with h | h
            · have := congrArg Prod.fst h; dsimp only at this; omega
            · have := (List.pairwise_cons.mp sorted2).1 _ h; dsimp only at this; omega
    have hne6 : (b * q).primeFactors.card ≠ 6 := fun h => by
      rcases h6 h with h11 | h17
      · exact hn11 h11
      · exact hn17 h17
    have hcard := primeCoordinates_length n
    rw [coords] at hcard; dsimp only [n] at hcard
    simp only [List.length_cons] at hcard
    omega
  have ht_mem_b : t ∈ b.primeFactors := by
    have htm : (t, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have htdvd : t ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp htm).1
    have ht_lt_q : t < q := by
      have hqmem' : (q, n.factorization q) ∈ (t, e) :: xs3 := by
        rcases List.mem_cons.mp qmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · exact h
      rcases List.mem_cons.mp hqmem' with h | h
      · have hteq : t = q := (congrArg Prod.fst h).symm
        obtain _ | ⟨y, _⟩ := xs3
        · exact absurd rfl hxs3_ne
        have hy_gt : t < y.1 := (List.pairwise_cons.mp sorted2).1 y List.mem_cons_self
        have hy_le : y.1 ≤ q := xmax y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        omega
      · exact (List.pairwise_cons.mp sorted2).1 _ h
    have htb : t ∣ b := by
      rcases ht_pr.dvd_mul.mp htdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq ht_pr hq).mp h; omega
    exact Nat.mem_primeFactors.mpr ⟨ht_pr, htb, bp⟩
  have ht_min_b : ∀ p ∈ b.primeFactors, 7 < p → t ≤ p := by
    intro p hp hp7
    have hpm : (p, n.factorization p) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp hp).2.1 _, np.ne'⟩, rfl⟩
    rw [coords] at hpm
    rcases List.mem_cons.mp hpm with h | h
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · exact ((List.pairwise_cons.mp sorted2).1 _ h).le

  have ht_gt307 : 307 < t := hgt307 t ht_mem_b (by omega)
  have ht_ge311 : 311 ≤ t := by
    have : t ≠ 309 := fun h => by subst h; exact absurd ht_pr (by norm_num)
    obtain ⟨kt, hkt⟩ := tail2.2.2.2.1; omega
  obtain _ | ⟨⟨r, f⟩, ys⟩ := xs3
  · simp at hge7
  have tail_r : TailFits (t + 2) ((r, f) :: ys) := tail3
  have ⟨htr_2, _, hr_pr, _hr_odd, hf_pos, tail_ys⟩ := tail_r
  have htr : t < r := by omega
  have hmin_ys : 2 ≤ ys.length := by simp only [List.length_cons] at hge7; omega
  have hys_ne : ys ≠ [] := by intro h; rw [h] at hmin_ys; simp at hmin_ys
  have single_ys : LastSingle ys := by
    cases ys with
    | nil => exact absurd rfl hys_ne
    | cons _ _ => exact single3
  have hlu_ys : ys.length ≤ 5 := by
    by_contra! bad
    have h0 : 315 * pMin 311 8 ≤ b * q := by
      rw [ne]
      have htail311 : TailFits 311 ((t, e) :: (r, f) :: ys) := ⟨ht_ge311, by omega, tail2.2.2⟩
      have hpm : pMin 311 8 ≤ number ((t, e) :: (r, f) :: ys) :=
        (pMin_mono_length (by decide : 1 ≤ 311) (by simp only [List.length_cons]; omega)).trans (pMin_le htail311)
      exact Nat.mul_le_mul_left 315 hpm
    exact (by decide +kernel : ¬ 315 * pMin 311 8 < 10^21) (h0.trans_lt bound)
  have hne_tr : b * q = 315 * t ^ e * r ^ f * number ys := by rw [ne, number_cons, number_cons]; dsimp only; ring
  have hsig_tr : ∑ d ∈ (b * q).divisors, d = 624 * powerSum t e * powerSum r f * divisorSum ys := by
    have hds : divisorSum ((t, e) :: (r, f) :: ys) = powerSum t e * (powerSum r f * divisorSum ys) := rfl
    rw [sig, hds]; ring
  have hnlt_tr : 315 * t ^ e * r ^ f * number ys < 10^21 := by rwa [← hne_tr]
  have hab_tr : 2 * (315 * t ^ e * r ^ f * number ys) < 624 * powerSum t e * powerSum r f * divisorSum ys := by
    rwa [← hne_tr, ← hsig_tr]
  have hprim_tr : ∀ d ∈ (315 * t ^ e * r ^ f * number ys).properDivisors, d.Deficient := by rwa [← hne_tr]
  have h4E_tr : 4 * (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) ≤ 315 * t ^ e * r ^ f * number ys := by
    rwa [← hne_tr, ← hsig_tr]
  have hE12_tr : (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) % 12 = 6 := by
    rwa [← hne_tr, ← hsig_tr]
  have h_r_bound : ∀ {t0 K ct : ℕ}, 311 ≤ t0 → 104 * (K + 2) * t0 ≤ 105 * (K + 1) * (t0 - 1) →
      ceiling (315 * t0) (K + 2) 6 = ct → t = t0 → r < ct := by
    intro t0 K ct ht0 halg hceil hteq
    subst hteq
    have hmt_lt : 315 * t ^ e * number ((r, f) :: ys) < 10^21 := by rw [number_cons, ← mul_assoc]; exact hnlt_tr
    have hab_t : 2 * (315 * t ^ e * number ((r, f) :: ys)) < 624 * powerSum t e * divisorSum ((r, f) :: ys) := by
      have hds : divisorSum ((r, f) :: ys) = powerSum r f * divisorSum ys := rfl
      rw [hds, number_cons]; linarith [hab_tr]
    have hps_lt := powerSum_mul_pred_lt ht_pr.two_le e
    have hdf : 624 * powerSum t e < 2 * (315 * t ^ e) := by
      have h1 : 624 * (powerSum t e * (t - 1)) < 624 * (t * t ^ e) := Nat.mul_lt_mul_of_pos_left hps_lt (by decide)
      have h2 : 624 * t ≤ 630 * (t - 1) := by omega
      have h3 : 624 * powerSum t e * (t - 1) < 2 * (315 * t ^ e) * (t - 1) := by
        calc 624 * powerSum t e * (t - 1)
            = 624 * (powerSum t e * (t - 1)) := by ring
          _ < 624 * (t * t ^ e) := h1
          _ = (624 * t) * t ^ e := by ring
          _ ≤ (630 * (t - 1)) * t ^ e := Nat.mul_le_mul_right (t ^ e) h2
          _ = 2 * (315 * t ^ e) * (t - 1) := by ring
      exact Nat.lt_of_mul_lt_mul_right h3
    have hdiv_le : 624 * powerSum t e / (2 * (315 * t ^ e) - 624 * powerSum t e) ≤ K := by
      have hdp : 0 < 2 * (315 * t ^ e) - 624 * powerSum t e := by omega
      have hlt_k : 624 * powerSum t e < (K + 1) * (2 * (315 * t ^ e) - 624 * powerSum t e) := by
        have hgoal_mul : (K + 2) * (624 * powerSum t e) * (t - 1) < 2 * (K + 1) * (315 * t ^ e) * (t - 1) := by
          have h1 : (K + 2) * (624 * powerSum t e) * (t - 1) = (K + 2) * 624 * (powerSum t e * (t - 1)) := by ring
          have h2 : (K + 2) * 624 * (powerSum t e * (t - 1)) < (K + 2) * 624 * (t * t ^ e) :=
            Nat.mul_lt_mul_of_pos_left hps_lt (by positivity)
          have h3 : (K + 2) * 624 * t ≤ 2 * (K + 1) * 315 * (t - 1) := by
            have h6 := Nat.mul_le_mul_left 6 halg
            have hl : 6 * (104 * (K + 2) * t) = (K + 2) * 624 * t := by ring
            have hr : 6 * (105 * (K + 1) * (t - 1)) = 2 * (K + 1) * 315 * (t - 1) := by ring
            omega
          have h4 : (K + 2) * 624 * (t * t ^ e) ≤ 2 * (K + 1) * (315 * t ^ e) * (t - 1) := by
            calc (K + 2) * 624 * (t * t ^ e)
                = ((K + 2) * 624 * t) * t ^ e := by ring
              _ ≤ (2 * (K + 1) * 315 * (t - 1)) * t ^ e := Nat.mul_le_mul_right (t ^ e) h3
              _ = 2 * (K + 1) * (315 * t ^ e) * (t - 1) := by ring
          omega
        have hlt2 : (K + 2) * (624 * powerSum t e) < 2 * (K + 1) * (315 * t ^ e) := Nat.lt_of_mul_lt_mul_right hgoal_mul
        have hsub : (K + 1) * (2 * (315 * t ^ e) - 624 * powerSum t e) + (K + 1) * (624 * powerSum t e) = (K + 1) * (2 * (315 * t ^ e)) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdf.le]
        have hlin : (K + 2) * (624 * powerSum t e) = 624 * powerSum t e + (K + 1) * (624 * powerSum t e) := by ring
        have hrhs : 2 * (K + 1) * (315 * t ^ e) = (K + 1) * (2 * (315 * t ^ e)) := by ring
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdp).mpr hlt_k)
    have hsu := (single_upper tail_r hab_t hdf rfl).1
    have hsu_K : r < (ys.length + 1) * (K + 2) := hsu.trans_le (Nat.mul_le_mul_left _ (by omega))
    have hpow_lim : 315 * t * r ^ (ys.length + 1) < 10^21 := by
      have hte : t ≤ t ^ e := Nat.le_self_pow (by omega) t
      have h1 : 315 * t * r ^ (ys.length + 1) ≤ 315 * t ^ e * number ((r, f) :: ys) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 315 hte) (power_min tail_r)
      exact h1.trans_lt hmt_lt
    have hcup := ceiling_bound (by omega : ys.length + 1 ≤ 6) hr_pr.pos hpow_lim hsu_K
    rwa [hceil] at hcup

  rw [hsig_tr, hne_tr]
  have ht_lo : 311 ≤ t := ht_ge311
  have ht_hi : t ≤ 313 := by obtain ⟨p0, hp0, hp7, hp313⟩ := hex; exact (ht_min_b p0 hp0 hp7).trans hp313
  have ht_mem : t ∈ hiPrimes := by
    have hst := range_sound hchk_hiPrimes_pl.down (ht_pr.odd_of_ne_two (by omega)) ht_lo (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hst
    have hr : rough t = true := rough_sound ht_pr (by omega)
    have hc : hiPrimes.contains t = true := by rcases hst with (h | h) | h; exact absurd hr h; exact absurd (decide_eq_true ht_pr) h; exact h
    exact List.contains_iff_mem.mp hc
  simp only [hiPrimes, List.mem_cons, List.not_mem_nil, or_false] at ht_mem
  rcases ht_mem with rfl | ht_m_0
  · exact prime_t311 e r f ys hr_pr htr (h_r_bound (t0 := 311) (K := 157) (ct := 795) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  · subst ht_m_0; exact prime_t313 e r f ys hr_pr htr (h_r_bound (t0 := 313) (K := 156) (ct := 790) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro b q hv3 h5b hne5 h6 h7b hgt307 hex hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 h7b hgt307 hex hb hq largest bound odd abundant primitive three_n hgt4
  have hE_nat : (E : ℤ) = (((∑ d ∈ (b * q).divisors, d) - 2 * (b * q) : ℕ) : ℤ) := by
    have hsig : (ArithmeticFunction.sigma 1 (b * q) : ℕ) = ∑ d ∈ (b * q).divisors, d := by
      simp [ArithmeticFunction.sigma_apply]
    have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
    dsimp only [E, n]
    rw [hsig]; omega
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    refine Finset.mem_filter.mpr ⟨hT hd, ?_⟩
    have hd_le : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    rw [hE_nat, ← eT]; exact_mod_cast hd_le
  · rw [hE_nat, ← eT]; simp
