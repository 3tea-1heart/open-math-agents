import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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



def bootGen (minM mult capB : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble capB m || Nat.ble (2*m) s) ||
    (Nat.ble minM m && (Nat.ble (s + 24 * mult) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (capB/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t capB m s (bootGen minM mult capB i (t+2)))

def bootStepGen (minM mult capB i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t capB m s (bootGen minM mult capB i (t+2))

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

def powLoop2 (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k + 1, m, s, s₀ =>
    Nat.ble cap m || (f m s && powLoop2 p cap f k (m * (p * p)) (s * (p * p) + s₀ * (p + 1)) s₀)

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

theorem powLoop2_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * (p * p) = m1) (hs : s * (p * p) + s₀ * (p + 1) = s1)
    (h1 : (Nat.ble cap m || f m s) = true)
    (h2 : powLoop2 p cap f k m1 s1 s₀ = true) :
    powLoop2 p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs
  rw [powLoop2]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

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

theorem bootGen_from_testOdd {minM mult capB i b m s count start : ℕ}
    (hpre : (Nat.ble minM m && (Nat.ble (s + 24 * mult) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (capB/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepGen minM mult capB i m s) count start = true) :
    bootGen minM mult capB (i + 1) b m s = true := by
  have hr : testRange b (min (capB/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t capB m s (bootGen minM mult capB i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold bootGen; rw [hpre, hr]; simp

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k minRem m s) count start = true) :
    walk z (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold walk step; dsimp only; rw [hhead, hr]; simp

def scanBoot_p17_r19 (m s : ℕ) : Bool := powers 19 71000000000 m s (bootGen 14535 5 71000000000 8 21)
def scanBoot_p17_r23 (m s : ℕ) : Bool := powers 23 71000000000 m s (bootGen 17595 5 71000000000 8 25)
def scanBoot_p17_r29 (m s : ℕ) : Bool := powers 29 71000000000 m s (bootGen 22185 5 71000000000 8 31)
def scanBoot_p17_r31 (m s : ℕ) : Bool := powers 31 71000000000 m s (bootGen 23715 5 71000000000 8 33)
def scanBoot_p17_r37 (m s : ℕ) : Bool := powers 37 78000000000 m s (bootGen 28305 6 78000000000 8 39)
def scanBoot_p17_r41 (m s : ℕ) : Bool := powers 41 78000000000 m s (bootGen 31365 6 78000000000 8 43)
def scanBoot_p17_r43 (m s : ℕ) : Bool := powers 43 71000000000 m s (bootGen 32895 5 71000000000 8 45)
def scanBoot_p17_r47 (m s : ℕ) : Bool := powers 47 71000000000 m s (bootGen 35955 5 71000000000 8 49)
def scanBoot_p17_r53 (m s : ℕ) : Bool := powers 53 71000000000 m s (bootGen 40545 5 71000000000 8 55)
def scanBoot_p17_r59 (m s : ℕ) : Bool := powers 59 71000000000 m s (bootGen 45135 5 71000000000 8 61)
def scanBoot_p17_r61 (m s : ℕ) : Bool := powers 61 71000000000 m s (bootGen 46665 5 71000000000 8 63)
def scanBoot_p17_r67 (m s : ℕ) : Bool := powers 67 71000000000 m s (bootGen 51255 5 71000000000 8 69)
def scanBoot_p17_r71 (m s : ℕ) : Bool := powers 71 71000000000 m s (bootGen 54315 5 71000000000 8 73)
def scanBoot_p17_r73 (m s : ℕ) : Bool := powers 73 71000000000 m s (bootGen 55845 5 71000000000 8 75)
def scanBoot_p17_r79 (m s : ℕ) : Bool := powers 79 71000000000 m s (bootGen 60435 5 71000000000 8 81)
def scanBoot_p17_r83 (m s : ℕ) : Bool := powers 83 71000000000 m s (bootGen 63495 5 71000000000 8 85)
def scanBoot_p17_r89 (m s : ℕ) : Bool := powers 89 71000000000 m s (bootGen 68085 5 71000000000 8 91)
def scanBoot_p17_r97 (m s : ℕ) : Bool := powers 97 71000000000 m s (bootGen 74205 5 71000000000 8 99)
def scanBoot_p17_r101 (m s : ℕ) : Bool := powers 101 71000000000 m s (bootGen 77265 5 71000000000 8 103)
def scanBoot_p17_r103 (m s : ℕ) : Bool := powers 103 71000000000 m s (bootGen 78795 5 71000000000 8 105)
def scanBoot_p19_r23 (m s : ℕ) : Bool := powers 23 71000000000 m s (bootGen 19665 5 71000000000 8 25)
def scanBoot_p19_r29 (m s : ℕ) : Bool := powers 29 71000000000 m s (bootGen 24795 5 71000000000 8 31)
def scanBoot_p19_r31 (m s : ℕ) : Bool := powers 31 71000000000 m s (bootGen 26505 5 71000000000 8 33)
def scanBoot_p19_r37 (m s : ℕ) : Bool := powers 37 71000000000 m s (bootGen 31635 5 71000000000 8 39)
def scanBoot_p19_r41 (m s : ℕ) : Bool := powers 41 71000000000 m s (bootGen 35055 5 71000000000 8 43)
def scanBoot_p19_r43 (m s : ℕ) : Bool := powers 43 71000000000 m s (bootGen 36765 5 71000000000 8 45)
def scanBoot_p19_r47 (m s : ℕ) : Bool := powers 47 71000000000 m s (bootGen 40185 5 71000000000 8 49)
def scanBoot_p19_r53 (m s : ℕ) : Bool := powers 53 71000000000 m s (bootGen 45315 5 71000000000 8 55)
def scanBoot_p19_r59 (m s : ℕ) : Bool := powers 59 71000000000 m s (bootGen 50445 5 71000000000 8 61)
def scanBoot_p19_r61 (m s : ℕ) : Bool := powers 61 71000000000 m s (bootGen 52155 5 71000000000 8 63)
def scanBoot_p19_r67 (m s : ℕ) : Bool := powers 67 71000000000 m s (bootGen 57285 5 71000000000 8 69)
def scanBoot_p19_r71 (m s : ℕ) : Bool := powers 71 71000000000 m s (bootGen 60705 5 71000000000 8 73)
def scanBoot_p19_r73 (m s : ℕ) : Bool := powers 73 71000000000 m s (bootGen 62415 5 71000000000 8 75)
def scanBoot_p19_r79 (m s : ℕ) : Bool := powers 79 71000000000 m s (bootGen 67545 5 71000000000 8 81)
def scanBoot_p19_r83 (m s : ℕ) : Bool := powers 83 71000000000 m s (bootGen 70965 5 71000000000 8 85)
def scanBoot_p19_r89 (m s : ℕ) : Bool := powers 89 71000000000 m s (bootGen 76095 5 71000000000 8 91)
def scanBoot_p19_r97 (m s : ℕ) : Bool := powers 97 71000000000 m s (bootGen 82935 5 71000000000 8 99)
def scanBoot_p19_r101 (m s : ℕ) : Bool := powers 101 71000000000 m s (bootGen 86355 5 71000000000 8 103)
def scanBoot_p19_r103 (m s : ℕ) : Bool := powers 103 71000000000 m s (bootGen 88065 5 71000000000 8 105)
def scanBoot_p19_r107 (m s : ℕ) : Bool := powers 107 71000000000 m s (bootGen 91485 5 71000000000 8 109)
def scanBoot_p23_r29 (m s : ℕ) : Bool := powers 29 71000000000 m s (bootGen 30015 5 71000000000 8 31)
def scanBoot_p23_r31 (m s : ℕ) : Bool := powers 31 71000000000 m s (bootGen 32085 5 71000000000 8 33)
def scanBoot_p23_r37 (m s : ℕ) : Bool := powers 37 71000000000 m s (bootGen 38295 5 71000000000 8 39)
def scanBoot_p23_r41 (m s : ℕ) : Bool := powers 41 71000000000 m s (bootGen 42435 5 71000000000 8 43)
def scanBoot_p23_r43 (m s : ℕ) : Bool := powers 43 71000000000 m s (bootGen 44505 5 71000000000 8 45)
def scanBoot_p23_r47 (m s : ℕ) : Bool := powers 47 71000000000 m s (bootGen 48645 5 71000000000 8 49)
def scanBoot_p23_r53 (m s : ℕ) : Bool := powers 53 71000000000 m s (bootGen 54855 5 71000000000 8 55)
def scanBoot_p23_r59 (m s : ℕ) : Bool := powers 59 71000000000 m s (bootGen 61065 5 71000000000 8 61)
def scanBoot_p23_r61 (m s : ℕ) : Bool := powers 61 71000000000 m s (bootGen 63135 5 71000000000 8 63)
def scanBoot_p23_r67 (m s : ℕ) : Bool := powers 67 71000000000 m s (bootGen 69345 5 71000000000 8 69)
def scanBoot_p23_r71 (m s : ℕ) : Bool := powers 71 71000000000 m s (bootGen 73485 5 71000000000 8 73)
def scanBoot_p23_r73 (m s : ℕ) : Bool := powers 73 71000000000 m s (bootGen 75555 5 71000000000 8 75)
def scanBoot_p23_r79 (m s : ℕ) : Bool := powers 79 90000000000 m s (bootGen 81765 8 90000000000 8 81)
def scanBoot_p23_r83 (m s : ℕ) : Bool := powers 83 71000000000 m s (bootGen 85905 5 71000000000 8 85)
def scanBoot_p23_r89 (m s : ℕ) : Bool := powers 89 71000000000 m s (bootGen 92115 5 71000000000 8 91)
def scanBoot_p23_r97 (m s : ℕ) : Bool := powers 97 71000000000 m s (bootGen 100395 5 71000000000 8 99)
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



theorem powLoop2_sound {p cap k M s₀ e0 r m0 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 0 < p) (hr : r < k) (ub : M * p ^ (e0 + 2 * r) < cap)
    (hm0 : M * p ^ e0 = m0) (hs1 : s₀ * powerSum p e0 = s1)
    (ok : powLoop2 p cap f k m0 s1 s₀ = true) :
    f (M * p ^ (e0 + 2 * r)) (s₀ * powerSum p (e0 + 2 * r)) = true := by
  subst hm0; subst hs1
  induction k generalizing e0 r with
  | zero => omega
  | succ k ih =>
    simp only [powLoop2, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have hle : M * p ^ e0 ≤ M * p ^ (e0 + 2 * r) :=
      Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp (by omega))
    have hok := ok.resolve_left (by omega)
    rcases r with _ | r
    · simpa only [Nat.mul_zero, Nat.add_zero] using hok.1
    · have hm_step : M * p ^ e0 * (p * p) = M * p ^ (e0 + 2) := by rw [pow_add]; ring
      have hs_step : s₀ * powerSum p e0 * (p * p) + s₀ * (p + 1) = s₀ * powerSum p (e0 + 2) := by
        rw [show e0 + 2 = (e0 + 1) + 1 by omega, powerSum_succ_mul, powerSum_succ_mul]; ring
      have harg : e0 + 2 + 2 * r = e0 + 2 * (r + 1) := by omega
      have hok2 := hok.2
      rw [hm_step, hs_step] at hok2
      have hres := ih (e0 := e0 + 2) (r := r) (by omega) (by rwa [harg]) hok2
      rwa [harg] at hres

theorem powers2_sound {p cap k m s m1 s1 e : ℕ} {f : ℕ → ℕ → Bool}
    (_hp : 5 ≤ p) (ep : 2 ≤ e) (_mp : 0 < m) (ek : e - 1 ≤ k) (ub : m * p ^ e < cap)
    (hm1 : m * p = m1) (hs1 : s * (p + 1) = s1)
    (ok : powLoop p cap f k m1 s1 s = true) :
    f (m * p ^ e) (s * powerSum p e) = true := by
  subst hm1; subst hs1
  have go : ∀ kk u m0 s0, 1 ≤ u → u ≤ kk → m0 * p ^ u < cap →
      powLoop p cap f kk m0 s0 s = true →
      f (m0 * p ^ u) (s0 * p ^ u + s * powerSum p (u - 1)) = true := by
    intro kk
    induction kk with
    | zero => intro u _ _ hu hle; omega
    | succ kk ih =>
      intro u m0 s0 hu hle hlt' hok'
      simp only [powLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok'
      have hstep : m0 * p < cap := lt_of_le_of_lt (Nat.mul_le_mul_left m0 (Nat.le_self_pow (by omega) p)) hlt'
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
            | succ r => simp only [Nat.add_sub_cancel]; rw [powerSum, add_comm]
          rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]; ring
        rw [hm_eq, hs_eq] at hres; exact hres
  have h1 : 1 ≤ e - 1 := by omega
  have hlt1 : (m * p) * p ^ (e - 1) < cap := by
    rw [mul_assoc, ← pow_succ', show e - 1 + 1 = e by omega]; exact ub
  have hres := go k (e - 1) (m * p) (s * (p + 1)) h1 ek hlt1 ok
  have hm_eq : m * p * p ^ (e - 1) = m * p ^ e := by
    rw [mul_assoc, ← pow_succ', show e - 1 + 1 = e by omega]
  have hs_eq : s * (p + 1) * p ^ (e - 1) + s * powerSum p (e - 1 - 1) = s * powerSum p e := by
    have hkey : ∀ r, 1 ≤ r → powerSum p (r + 1) = (p + 1) * p ^ r + powerSum p (r - 1) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases r with _ | r
        · simp [powerSum]; ring
        · rw [show r + 1 + 1 + 1 = (r + 1 + 1) + 1 by omega, powerSum_succ_mul, ih (by omega)]
          simp only [Nat.add_sub_cancel]; rw [powerSum_succ_mul p r, pow_succ]; ring
    have he1 : e - 1 + 1 = e := by omega
    calc s * (p + 1) * p ^ (e - 1) + s * powerSum p (e - 1 - 1)
        = s * ((p + 1) * p ^ (e - 1) + powerSum p (e - 1 - 1)) := by ring
      _ = s * powerSum p (e - 1 + 1) := by rw [hkey (e - 1) h1]
      _ = s * powerSum p e := by rw [he1]
  rw [hm_eq, hs_eq] at hres; exact hres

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

def Covers32 (gaps : List ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled32 (gaps : List ℕ) (m : ℕ) := ∃ n : ℕ, 2 * m ≤ 3 * n ∧ Covers32 gaps m.properDivisors n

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

private def grow32 (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d + g ≤ n) && grow32 g m t (n + d) d L

private theorem enlarge32 {gaps : List ℕ} {g : ℕ} (gb : ∀ z ∈ gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers32 gaps S n) (h : grow32 g m t n last L = true) : Covers32 gaps m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow32, decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T, ht, e⟩ := cov z (hz.trans h) ok
    exact ⟨T, ht.trans sub, e⟩
  | cons a L ih =>
    simp only [grow32, Bool.and_eq_true, decide_eq_true_eq] at h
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

private def bank32 (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬ p ∣ d))

private def bankOK32 (B : List ℕ) (m p : ℕ) :=
  (bank32 B p).Nodup ∧ (∀ d ∈ bank32 B p, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible32 (bank32 B p) (r + j * p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK32 B m p) := by
  unfold bankOK32; infer_instance

private def seedCheck32 (gaps : List ℕ) (base g k n last : ℕ) (L D : List ℕ) (prs : List ℕ) : Prop :=
  (∀ z ∈ gaps, z ≤ g) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ base ∧ d < base ∧ d ≤ last) ∧
  (List.range (k + 1)).all (fun z => decide (z ∈ gaps) || possible32 L z) = true ∧
  grow32 g base n k last D = true ∧ 2 * base ≤ 3 * n ∧
  ∀ p ∈ prs, bankOK32 ((L ++ D).take 16) base p

private instance (gaps : List ℕ) (base g k n last : ℕ) (L D prs : List ℕ) :
    Decidable (seedCheck32 gaps base g k n last L D prs) := by
  unfold seedCheck32; infer_instance

private theorem seed_to_cov {gaps : List ℕ} {base g k n last : ℕ} {L D prs : List ℕ}
    (h : seedCheck32 gaps base g k n last L D prs) :
    (∀ z ∈ gaps, z ≤ g) ∧ Covers32 gaps base.properDivisors n ∧ 2 * base ≤ 3 * n ∧ ∀ p ∈ prs, bankOK32 ((L ++ D).take 16) base p := by
  obtain ⟨gb, nod, ld, cov, gr, le, bk⟩ := h
  refine ⟨gb, enlarge32 gb (fun d hd => by
    obtain ⟨dv, lt, _⟩ := ld d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨dv, lt⟩) (fun x hx => (ld x (List.mem_toFinset.mp hx)).2.2) ?_ gr, le, bk⟩
  intro z hz ok
  have h0 := List.all_eq_true.mp cov z (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
  exact possible32_sound nod (h0.resolve_left ok)

def Reserve32 (gaps : List ℕ) (B p : ℕ) : Prop :=
  ∀ z : ℕ, 2 * B < 3 * z →
    ∃ v : ℕ, v ≤ z / p ∧ (z / p - v) ∉ gaps ∧
      ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ x ∈ T, x = z % p + v * p

private theorem lift32 {gaps : List ℕ} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled32 gaps A) (hp : p.Prime) (reserve : Reserve32 gaps B p) : Scaled32 gaps (A * p) := by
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

private theorem lift_powers32 {gaps : List ℕ} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled32 gaps A) (hp : p.Prime) (reserve : Reserve32 gaps B p) (e : ℕ) : Scaled32 gaps (A * p ^ e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact lift32 (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

private theorem small_reserve_gen {gaps : List ℕ} {B p g : ℕ} {BL : List ℕ}
    (gb : ∀ z ∈ gaps, z ≤ g) (hp : p.Prime) (bk : bankOK32 BL B p)
    (safe : 3 * ((g + 9) * p) ≤ 2 * B) : Reserve32 gaps B p := by
  intro z hz
  obtain ⟨nod, bd, cb⟩ := bk
  obtain ⟨j, jb, ok⟩ := cb (z % p) (List.mem_range.mpr (Nat.mod_lt z hp.pos))
  have jl := List.mem_range.mp jb
  obtain ⟨T, sub, sum⟩ := possible32_sound nod ok
  have hdiv : g + 9 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hng : z / p - j ∉ gaps := fun hg => by have := gb _ hg; omega
  refine ⟨j, by omega, hng, T, fun d hd => ?_, fun d hd => (bd d (List.mem_toFinset.mp (sub hd))).2.2, sum⟩
  obtain ⟨dv, lt, _⟩ := bd d (List.mem_toFinset.mp (sub hd))
  exact Nat.mem_properDivisors.mpr ⟨dv, lt⟩

def noRun (gaps : List ℕ) (r : ℕ) : Bool :=
  gaps.all fun x => (List.range (r + 1)).any fun j => decide (j ≤ x ∧ x - j ∉ gaps)

private theorem large_reserve_run {gaps : List ℕ} {g v_lo r_len mult p B : ℕ}
    (sc : Scaled32 gaps B) (hgb : ∀ z ∈ gaps, z ≤ g) (hnr : noRun gaps r_len = true)
    (hp : p.Prime) (hvlo : g < v_lo * p) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (size : mult * p ≤ B) (nd : ¬ p ∣ B) : Reserve32 gaps B p := by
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
  have hex : ∃ j ≤ r_len, y - j ∉ gaps := by
    by_cases hy : y ∈ gaps
    · have hall := List.all_eq_true.mp hnr y hy
      obtain ⟨j, hj_mem, hj_ok⟩ := List.any_eq_true.mp hall
      simp only [List.mem_range, decide_eq_true_eq] at hj_mem hj_ok
      exact ⟨j, by omega, hj_ok.2⟩
    · exact ⟨0, Nat.zero_le _, by simpa using hy⟩
  obtain ⟨j, hj_le, hyj_ng⟩ := hex
  have hv_le : v_lo + j ≤ z / p := by omega
  have hsub_eq : z / p - (v_lo + j) = y - j := by dsimp only [y]; omega
  have hs_ng : z % p + (v_lo + j) * p ∉ gaps := by
    intro hg
    have := hgb _ hg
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

theorem bootGen_bound {minM mult capB b m s i : ℕ} (ok : bootGen minM mult capB i b m s = true) (df : s < 2 * m) (h : m < capB) :
    minM ≤ m ∧ (s + 24 * mult ≤ 2 * m ∨ mult * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootGen] at ok
  | succ i =>
    simp only [bootGen, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootGen_extend {minM mult capB b m s i t e : ℕ} (ok : bootGen minM mult capB i b m s = true) (df : s < 2 * m)
    (h : m < capB) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (hcap_le : capB ≤ 10^21) (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < capB) :
    bootGen minM mult capB (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [bootGen] at ok
  | succ i =>
    simp only [bootGen, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ capB / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp hcap_le le (v.resolve_left nt)

theorem widthGen {minM mult capB m s t e b i : ℕ} {xs : Coordinates}
    (hmult_pos : 0 < mult) (hcap : mult * 10^21 ≤ capB * capB) (hminM : minM ≤ capB)
    (ok : m < capB → bootGen minM mult capB i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : minM ≤ m ∧ mult * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < capB
    · exact (bootGen_bound (ok h) df h).1
    · omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < capB := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have h1 : capB ≤ mult * number ((t, e) :: xs) :=
      big.trans (bad.le.trans (Nat.mul_le_mul_left mult t1))
    have h2 : capB * capB ≤ m * (mult * number ((t, e) :: xs)) := Nat.mul_le_mul big h1
    have h3 : m * (mult * number ((t, e) :: xs)) = mult * (m * number ((t, e) :: xs)) := by ring
    have h4 : mult * (m * number ((t, e) :: xs)) < mult * 10^21 := Nat.mul_lt_mul_of_pos_left nlt hmult_pos
    omega
  rcases (bootGen_bound (ok h) df h).2 with bound | hceil
  · have d : 24 * mult ≤ 2 * m - s := by omega
    have hdt : 24 * mult * t ≤ t * (2 * m - s) := by
      rw [mul_comm t]; exact Nat.mul_le_mul_right t d
    have h2m : 2 * m * (xs.length + 1) ≤ 2 * m * 12 := Nat.mul_le_mul_left (2 * m) len
    nlinarith only [slope', bad, hdt, h2m]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail_gen {gaps : List ℕ} {g v_lo r_len minM mult capB : ℕ} {xs : Coordinates} {b m s i : ℕ}
    (hgb : ∀ z ∈ gaps, z ≤ g) (hnr : noRun gaps r_len = true)
    (hvlo : g < v_lo * b) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (hcap : mult * 10^21 ≤ capB * capB) (hcap_le : capB ≤ 10^21) (hminM : minM ≤ capB)
    (sc : Scaled32 gaps m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : capB ≤ m * 9 ^ i) (ok : m < capB → bootGen minM mult capB i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := widthGen (by omega) hcap hminM ok df fit len nlt ab
    have hvlo_t : g < v_lo * t := lt_of_lt_of_le hvlo (Nat.mul_le_mul_left v_lo bt)
    have bank := large_reserve_run sc hgb hnr tp hvlo_t hmult w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : capB ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < capB → bootGen minM mult capB (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootGen_extend (ok h) df h mp bt tp ep (by omega) hcap_le ceilingLim sm
    have hvlo_next : g < v_lo * (t + 2) := lt_of_lt_of_le hvlo_t (Nat.mul_le_mul_left v_lo (by omega))
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih hvlo_next st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

theorem two_dvd_divisorSum_of_lastSingle {xs : Coordinates} {b : ℕ}
    (hne : xs ≠ []) (fit : TailFits b xs) (rep : LastSingle xs) : 2 ∣ divisorSum xs := by
  induction xs generalizing b with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    obtain ⟨p, e⟩ := x
    cases rest with
    | nil =>
      simp only [LastSingle] at rep
      subst rep
      obtain ⟨kp, hkp⟩ := fit.2.2.2.1
      simp only [divisorSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, powerSum, Nat.zero_add, pow_one]
      exact ⟨kp + 1, by omega⟩
    | cons y ys =>
      have hsub := ih (List.cons_ne_nil _ _) fit.2.2.2.2.2 rep
      simp only [divisorSum, List.map_cons, List.prod_cons]
      exact dvd_mul_of_dvd_right hsub _

theorem three_dvd_powerSum_of_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    simp only [Nat.zero_add, powerSum, pow_one]
    omega
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, powerSum_succ_mul, powerSum_succ_mul]
    have h2 : p * (p * powerSum p (2 * k + 1) + 1) + 1 =
        powerSum p (2 * k + 1) * (p * p) + (p + 1) := by ring
    rw [h2]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (by omega)

theorem cofactor_facts_45 {n v5 : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) (_hv5 : 1 ≤ v5) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: xs) :
    n = 9 * 5^v5 * number xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, v5) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 9 * 5^v5 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * number xs) = 9 * 5 ^ v5 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 v5 * divisorSum xs) =
      ∑ d ∈ (3^2 * (5^v5 * number xs)).divisors, d at h
    have hn' : 3^2 * (5^v5 * number xs) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide] at h
    linarith [show 13 * (powerSum 5 v5 * divisorSum xs) = 13 * powerSum 5 v5 * divisorSum xs by ring]
  let M := number ((5, v5) :: xs)
  let S := divisorSum ((5, v5) :: xs)
  have hM_eq : M = 5^v5 * number xs := by dsimp [M, number_cons]
  have hS_eq : S = powerSum 5 v5 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons]
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, v5) :: xs)
  have hd3_eq : n = 3 * d3 := by rw [nEq]; dsimp [d3, number_cons]; ring
  have prop3 : d3 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hd3_eq]
    exact ⟨dvd_mul_left d3 3, by have : 0 < d3 := number_pos validPrev3.1; omega⟩
  have def3 := (deficient_iff_divisorSum_lt validPrev3).mp (hprim d3 prop3)
  change powerSum 3 1 * S < 2 * (3^1 * M) at def3
  rw [show powerSum 3 1 = 4 by decide, pow_one] at def3
  have hM_n : n = 9 * M := by rw [nEq, hM_eq]; ring
  have prop0 : M ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hM_n]
    exact ⟨dvd_mul_left M 9, by omega⟩
  have def0 := (deficient_iff_divisorSum_lt valid5).mp (hprim M prop0)
  change S < 2 * M at def0
  have hsig_S : (∑ d ∈ n.divisors, d) = 13 * S := by rw [sigmaEq, hS_eq]; ring
  refine ⟨nEq, sigmaEq, ?_⟩
  rw [hsig_S, hM_n]; omega

private def gaps_p17_r19 : List ℕ := [2, 7, 11]
private def seed_p17_r19_pl : PLift (seedCheck32 gaps_p17_r19 14535 11 38 13533 17 [1, 3, 5, 9, 15, 17] [19, 45, 51, 57, 85, 95, 153, 171, 255, 285, 323, 765, 855, 969, 1615, 2907, 4845] [17, 19]) := ⟨by decide +kernel⟩
private def norun_p17_r19_pl : PLift (noRun gaps_p17_r19 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r23 : List ℕ := [2, 7, 11]
private def seed_p17_r23_pl : PLift (seedCheck32 gaps_p17_r23 17595 11 38 16089 17 [1, 3, 5, 9, 15, 17] [23, 45, 51, 69, 85, 115, 153, 207, 255, 345, 391, 765, 1035, 1173, 1955, 3519, 5865] [17, 23]) := ⟨by decide +kernel⟩
private def norun_p17_r23_pl : PLift (noRun gaps_p17_r23 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r29 : List ℕ := [2, 7, 11]
private def seed_p17_r29_pl : PLift (seedCheck32 gaps_p17_r29 22185 11 67 19923 29 [1, 3, 5, 9, 15, 17, 29] [45, 51, 85, 87, 145, 153, 255, 261, 435, 493, 765, 1305, 1479, 2465, 4437, 7395] [17, 29]) := ⟨by decide +kernel⟩
private def norun_p17_r29_pl : PLift (noRun gaps_p17_r29 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r31 : List ℕ := [2, 7, 11]
private def seed_p17_r31_pl : PLift (seedCheck32 gaps_p17_r31 23715 11 69 21201 31 [1, 3, 5, 9, 15, 17, 31] [45, 51, 85, 93, 153, 155, 255, 279, 465, 527, 765, 1395, 1581, 2635, 4743, 7905] [17, 31]) := ⟨by decide +kernel⟩
private def norun_p17_r31_pl : PLift (noRun gaps_p17_r31 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r37 : List ℕ := [2, 7, 11, 39]
private def seed_p17_r37_pl : PLift (seedCheck32 gaps_p17_r37 28305 39 92 25007 45 [1, 3, 5, 9, 15, 17, 37, 45] [51, 85, 111, 153, 185, 255, 333, 555, 629, 765, 1665, 1887, 3145, 5661, 9435] [17, 37]) := ⟨by decide +kernel⟩
private def norun_p17_r37_pl : PLift (noRun gaps_p17_r37 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r41 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r41_pl : PLift (seedCheck32 gaps_p17_r41 31365 43 143 27559 51 [1, 3, 5, 9, 15, 17, 41, 45, 51] [85, 123, 153, 205, 255, 369, 615, 697, 765, 1845, 2091, 3485, 6273, 10455] [17, 41]) := ⟨by decide +kernel⟩
private def norun_p17_r41_pl : PLift (noRun gaps_p17_r41 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r43 : List ℕ := [2, 7, 11, 39]
private def seed_p17_r43_pl : PLift (seedCheck32 gaps_p17_r43 32895 39 98 28841 45 [1, 3, 5, 9, 15, 17, 43, 45] [51, 85, 129, 153, 215, 255, 387, 645, 731, 765, 1935, 2193, 3655, 6579, 10965] [17, 43]) := ⟨by decide +kernel⟩
private def norun_p17_r43_pl : PLift (noRun gaps_p17_r43 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r47 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r47_pl : PLift (seedCheck32 gaps_p17_r47 35955 43 98 31393 47 [1, 3, 5, 9, 15, 17, 45, 47] [51, 85, 141, 153, 235, 255, 423, 705, 765, 799, 2115, 2397, 3995, 7191, 11985] [17, 47]) := ⟨by decide +kernel⟩
private def norun_p17_r47_pl : PLift (noRun gaps_p17_r47 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r53 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r53_pl : PLift (seedCheck32 gaps_p17_r53 40545 43 102 35227 51 [1, 3, 5, 9, 15, 17, 45, 51] [53, 85, 153, 159, 255, 265, 477, 765, 795, 901, 2385, 2703, 4505, 8109, 13515] [17, 53]) := ⟨by decide +kernel⟩
private def norun_p17_r53_pl : PLift (noRun gaps_p17_r53 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r59 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r59_pl : PLift (seedCheck32 gaps_p17_r59 45135 43 102 39061 51 [1, 3, 5, 9, 15, 17, 45, 51] [59, 85, 153, 177, 255, 295, 531, 765, 885, 1003, 2655, 3009, 5015, 9027, 15045] [17, 59]) := ⟨by decide +kernel⟩
private def norun_p17_r59_pl : PLift (noRun gaps_p17_r59 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r61 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r61_pl : PLift (seedCheck32 gaps_p17_r61 46665 43 163 40339 61 [1, 3, 5, 9, 15, 17, 45, 51, 61] [85, 153, 183, 255, 305, 549, 765, 915, 1037, 2745, 3111, 5185, 9333, 15555] [17, 61]) := ⟨by decide +kernel⟩
private def norun_p17_r61_pl : PLift (noRun gaps_p17_r61 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r67 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r67_pl : PLift (seedCheck32 gaps_p17_r67 51255 43 169 44173 67 [1, 3, 5, 9, 15, 17, 45, 51, 67] [85, 153, 201, 255, 335, 603, 765, 1005, 1139, 3015, 3417, 5695, 10251, 17085] [17, 67]) := ⟨by decide +kernel⟩
private def norun_p17_r67_pl : PLift (noRun gaps_p17_r67 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r71 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r71_pl : PLift (seedCheck32 gaps_p17_r71 54315 43 173 46729 71 [1, 3, 5, 9, 15, 17, 45, 51, 71] [85, 153, 213, 255, 355, 639, 765, 1065, 1207, 3195, 3621, 6035, 10863, 18105] [17, 71]) := ⟨by decide +kernel⟩
private def norun_p17_r71_pl : PLift (noRun gaps_p17_r71 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r73 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r73_pl : PLift (seedCheck32 gaps_p17_r73 55845 43 175 48007 73 [1, 3, 5, 9, 15, 17, 45, 51, 73] [85, 153, 219, 255, 365, 657, 765, 1095, 1241, 3285, 3723, 6205, 11169, 18615] [17, 73]) := ⟨by decide +kernel⟩
private def norun_p17_r73_pl : PLift (noRun gaps_p17_r73 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r79 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r79_pl : PLift (seedCheck32 gaps_p17_r79 60435 43 181 51841 79 [1, 3, 5, 9, 15, 17, 45, 51, 79] [85, 153, 237, 255, 395, 711, 765, 1185, 1343, 3555, 4029, 6715, 12087, 20145] [17, 79]) := ⟨by decide +kernel⟩
private def norun_p17_r79_pl : PLift (noRun gaps_p17_r79 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r83 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r83_pl : PLift (seedCheck32 gaps_p17_r83 63495 43 185 54397 83 [1, 3, 5, 9, 15, 17, 45, 51, 83] [85, 153, 249, 255, 415, 747, 765, 1245, 1411, 3735, 4233, 7055, 12699, 21165] [17, 83]) := ⟨by decide +kernel⟩
private def norun_p17_r83_pl : PLift (noRun gaps_p17_r83 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r89 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r89_pl : PLift (seedCheck32 gaps_p17_r89 68085 43 187 58231 85 [1, 3, 5, 9, 15, 17, 45, 51, 85] [89, 153, 255, 267, 445, 765, 801, 1335, 1513, 4005, 4539, 7565, 13617, 22695] [17, 89]) := ⟨by decide +kernel⟩
private def norun_p17_r89_pl : PLift (noRun gaps_p17_r89 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r97 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r97_pl : PLift (seedCheck32 gaps_p17_r97 74205 43 187 63343 85 [1, 3, 5, 9, 15, 17, 45, 51, 85] [97, 153, 255, 291, 485, 765, 873, 1455, 1649, 4365, 4947, 8245, 14841, 24735] [17, 97]) := ⟨by decide +kernel⟩
private def norun_p17_r97_pl : PLift (noRun gaps_p17_r97 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r101 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r101_pl : PLift (seedCheck32 gaps_p17_r101 77265 43 187 65899 85 [1, 3, 5, 9, 15, 17, 45, 51, 85] [101, 153, 255, 303, 505, 765, 909, 1515, 1717, 4545, 5151, 8585, 15453, 25755] [17, 101]) := ⟨by decide +kernel⟩
private def norun_p17_r101_pl : PLift (noRun gaps_p17_r101 1 = true) := ⟨by decide +kernel⟩
private def gaps_p17_r103 : List ℕ := [2, 7, 11, 39, 43]
private def seed_p17_r103_pl : PLift (seedCheck32 gaps_p17_r103 78795 43 187 67177 85 [1, 3, 5, 9, 15, 17, 45, 51, 85] [103, 153, 255, 309, 515, 765, 927, 1545, 1751, 4635, 5253, 8755, 15759, 26265] [17, 103]) := ⟨by decide +kernel⟩
private def norun_p17_r103_pl : PLift (noRun gaps_p17_r103 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r23 : List ℕ := [2, 7, 11]
private def seed_p19_r23_pl : PLift (seedCheck32 gaps_p19_r23 19665 11 63 17763 23 [1, 3, 5, 9, 15, 19, 23] [45, 57, 69, 95, 115, 171, 207, 285, 345, 437, 855, 1035, 1311, 2185, 3933, 6555] [19, 23]) := ⟨by decide +kernel⟩
private def norun_p19_r23_pl : PLift (noRun gaps_p19_r23 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r29 : List ℕ := [2, 7, 11, 26]
private def seed_p19_r29_pl : PLift (seedCheck32 gaps_p19_r29 24795 26 99 21978 45 [1, 3, 5, 9, 15, 19, 29, 45] [57, 87, 95, 145, 171, 261, 285, 435, 551, 855, 1305, 1653, 2755, 4959, 8265] [19, 29]) := ⟨by decide +kernel⟩
private def norun_p19_r29_pl : PLift (noRun gaps_p19_r29 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r31 : List ℕ := [2, 7, 11, 26]
private def seed_p19_r31_pl : PLift (seedCheck32 gaps_p19_r31 26505 26 101 23388 45 [1, 3, 5, 9, 15, 19, 31, 45] [57, 93, 95, 155, 171, 279, 285, 465, 589, 855, 1395, 1767, 2945, 5301, 8835] [19, 31]) := ⟨by decide +kernel⟩
private def norun_p19_r31_pl : PLift (noRun gaps_p19_r31 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r37 : List ℕ := [2, 7, 11, 26]
private def seed_p19_r37_pl : PLift (seedCheck32 gaps_p19_r37 31635 26 107 27618 45 [1, 3, 5, 9, 15, 19, 37, 45] [57, 95, 111, 171, 185, 285, 333, 555, 703, 855, 1665, 2109, 3515, 6327, 10545] [19, 37]) := ⟨by decide +kernel⟩
private def norun_p19_r37_pl : PLift (noRun gaps_p19_r37 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r41 : List ℕ := [2, 7, 11, 26]
private def seed_p19_r41_pl : PLift (seedCheck32 gaps_p19_r41 35055 26 111 30438 45 [1, 3, 5, 9, 15, 19, 41, 45] [57, 95, 123, 171, 205, 285, 369, 615, 779, 855, 1845, 2337, 3895, 7011, 11685] [19, 41]) := ⟨by decide +kernel⟩
private def norun_p19_r41_pl : PLift (noRun gaps_p19_r41 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r43 : List ℕ := [2, 7, 11, 26, 41]
private def seed_p19_r43_pl : PLift (seedCheck32 gaps_p19_r43 36765 41 98 31833 45 [1, 3, 5, 9, 15, 19, 43, 45] [57, 95, 129, 171, 215, 285, 387, 645, 817, 855, 1935, 2451, 4085, 7353, 12255] [19, 43]) := ⟨by decide +kernel⟩
private def norun_p19_r43_pl : PLift (noRun gaps_p19_r43 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r47 : List ℕ := [2, 7, 11, 26, 41]
private def seed_p19_r47_pl : PLift (seedCheck32 gaps_p19_r47 40185 41 102 34653 47 [1, 3, 5, 9, 15, 19, 45, 47] [57, 95, 141, 171, 235, 285, 423, 705, 855, 893, 2115, 2679, 4465, 8037, 13395] [19, 47]) := ⟨by decide +kernel⟩
private def norun_p19_r47_pl : PLift (noRun gaps_p19_r47 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r53 : List ℕ := [2, 7, 11, 26, 41]
private def seed_p19_r53_pl : PLift (seedCheck32 gaps_p19_r53 45315 41 108 38883 53 [1, 3, 5, 9, 15, 19, 45, 53] [57, 95, 159, 171, 265, 285, 477, 795, 855, 1007, 2385, 3021, 5035, 9063, 15105] [19, 53]) := ⟨by decide +kernel⟩
private def norun_p19_r53_pl : PLift (noRun gaps_p19_r53 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r59 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r59_pl : PLift (seedCheck32 gaps_p19_r59 50445 56 156 43098 59 [1, 3, 5, 9, 15, 19, 45, 57, 59] [95, 171, 177, 285, 295, 531, 855, 885, 1121, 2655, 3363, 5605, 10089, 16815] [19, 59]) := ⟨by decide +kernel⟩
private def norun_p19_r59_pl : PLift (noRun gaps_p19_r59 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r61 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r61_pl : PLift (seedCheck32 gaps_p19_r61 52155 56 158 44508 61 [1, 3, 5, 9, 15, 19, 45, 57, 61] [95, 171, 183, 285, 305, 549, 855, 915, 1159, 2745, 3477, 5795, 10431, 17385] [19, 61]) := ⟨by decide +kernel⟩
private def norun_p19_r61_pl : PLift (noRun gaps_p19_r61 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r67 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r67_pl : PLift (seedCheck32 gaps_p19_r67 57285 56 164 48738 67 [1, 3, 5, 9, 15, 19, 45, 57, 67] [95, 171, 201, 285, 335, 603, 855, 1005, 1273, 3015, 3819, 6365, 11457, 19095] [19, 67]) := ⟨by decide +kernel⟩
private def norun_p19_r67_pl : PLift (noRun gaps_p19_r67 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r71 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r71_pl : PLift (seedCheck32 gaps_p19_r71 60705 56 168 51558 71 [1, 3, 5, 9, 15, 19, 45, 57, 71] [95, 171, 213, 285, 355, 639, 855, 1065, 1349, 3195, 4047, 6745, 12141, 20235] [19, 71]) := ⟨by decide +kernel⟩
private def norun_p19_r71_pl : PLift (noRun gaps_p19_r71 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r73 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r73_pl : PLift (seedCheck32 gaps_p19_r73 62415 56 170 52968 73 [1, 3, 5, 9, 15, 19, 45, 57, 73] [95, 171, 219, 285, 365, 657, 855, 1095, 1387, 3285, 4161, 6935, 12483, 20805] [19, 73]) := ⟨by decide +kernel⟩
private def norun_p19_r73_pl : PLift (noRun gaps_p19_r73 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r79 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r79_pl : PLift (seedCheck32 gaps_p19_r79 67545 56 176 57198 79 [1, 3, 5, 9, 15, 19, 45, 57, 79] [95, 171, 237, 285, 395, 711, 855, 1185, 1501, 3555, 4503, 7505, 13509, 22515] [19, 79]) := ⟨by decide +kernel⟩
private def norun_p19_r79_pl : PLift (noRun gaps_p19_r79 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r83 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r83_pl : PLift (seedCheck32 gaps_p19_r83 70965 56 180 60018 83 [1, 3, 5, 9, 15, 19, 45, 57, 83] [95, 171, 249, 285, 415, 747, 855, 1245, 1577, 3735, 4731, 7885, 14193, 23655] [19, 83]) := ⟨by decide +kernel⟩
private def norun_p19_r83_pl : PLift (noRun gaps_p19_r83 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r89 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r89_pl : PLift (seedCheck32 gaps_p19_r89 76095 56 186 64248 89 [1, 3, 5, 9, 15, 19, 45, 57, 89] [95, 171, 267, 285, 445, 801, 855, 1335, 1691, 4005, 5073, 8455, 15219, 25365] [19, 89]) := ⟨by decide +kernel⟩
private def norun_p19_r89_pl : PLift (noRun gaps_p19_r89 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r97 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r97_pl : PLift (seedCheck32 gaps_p19_r97 82935 56 192 69888 95 [1, 3, 5, 9, 15, 19, 45, 57, 95] [97, 171, 285, 291, 485, 855, 873, 1455, 1843, 4365, 5529, 9215, 16587, 27645] [19, 97]) := ⟨by decide +kernel⟩
private def norun_p19_r97_pl : PLift (noRun gaps_p19_r97 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r101 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r101_pl : PLift (seedCheck32 gaps_p19_r101 86355 56 192 72708 95 [1, 3, 5, 9, 15, 19, 45, 57, 95] [101, 171, 285, 303, 505, 855, 909, 1515, 1919, 4545, 5757, 9595, 17271, 28785] [19, 101]) := ⟨by decide +kernel⟩
private def norun_p19_r101_pl : PLift (noRun gaps_p19_r101 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r103 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r103_pl : PLift (seedCheck32 gaps_p19_r103 88065 56 192 74118 95 [1, 3, 5, 9, 15, 19, 45, 57, 95] [103, 171, 285, 309, 515, 855, 927, 1545, 1957, 4635, 5871, 9785, 17613, 29355] [19, 103]) := ⟨by decide +kernel⟩
private def norun_p19_r103_pl : PLift (noRun gaps_p19_r103 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19_r107 : List ℕ := [2, 7, 11, 26, 41, 56]
private def seed_p19_r107_pl : PLift (seedCheck32 gaps_p19_r107 91485 56 192 76938 95 [1, 3, 5, 9, 15, 19, 45, 57, 95] [107, 171, 285, 321, 535, 855, 963, 1605, 2033, 4815, 6099, 10165, 18297, 30495] [19, 107]) := ⟨by decide +kernel⟩
private def norun_p19_r107_pl : PLift (noRun gaps_p19_r107 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r29 : List ℕ := [2, 7, 11, 22]
private def seed_p23_r29_pl : PLift (seedCheck32 gaps_p23_r29 30015 22 107 26122 45 [1, 3, 5, 9, 15, 23, 29, 45] [69, 87, 115, 145, 207, 261, 345, 435, 667, 1035, 1305, 2001, 3335, 6003, 10005] [23, 29]) := ⟨by decide +kernel⟩
private def norun_p23_r29_pl : PLift (noRun gaps_p23_r29 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r31 : List ℕ := [2, 7, 11, 22]
private def seed_p23_r31_pl : PLift (seedCheck32 gaps_p23_r31 32085 22 109 27796 45 [1, 3, 5, 9, 15, 23, 31, 45] [69, 93, 115, 155, 207, 279, 345, 465, 713, 1035, 1395, 2139, 3565, 6417, 10695] [23, 31]) := ⟨by decide +kernel⟩
private def norun_p23_r31_pl : PLift (noRun gaps_p23_r31 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r37 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r37_pl : PLift (seedCheck32 gaps_p23_r37 38295 34 103 32806 45 [1, 3, 5, 9, 15, 23, 37, 45] [69, 111, 115, 185, 207, 333, 345, 555, 851, 1035, 1665, 2553, 4255, 7659, 12765] [23, 37]) := ⟨by decide +kernel⟩
private def norun_p23_r37_pl : PLift (noRun gaps_p23_r37 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r41 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r41_pl : PLift (seedCheck32 gaps_p23_r41 42435 34 107 36154 45 [1, 3, 5, 9, 15, 23, 41, 45] [69, 115, 123, 205, 207, 345, 369, 615, 943, 1035, 1845, 2829, 4715, 8487, 14145] [23, 41]) := ⟨by decide +kernel⟩
private def norun_p23_r41_pl : PLift (noRun gaps_p23_r41 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r43 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r43_pl : PLift (seedCheck32 gaps_p23_r43 44505 34 109 37828 45 [1, 3, 5, 9, 15, 23, 43, 45] [69, 115, 129, 207, 215, 345, 387, 645, 989, 1035, 1935, 2967, 4945, 8901, 14835] [23, 43]) := ⟨by decide +kernel⟩
private def norun_p23_r43_pl : PLift (noRun gaps_p23_r43 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r47 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r47_pl : PLift (seedCheck32 gaps_p23_r47 48645 34 113 41176 47 [1, 3, 5, 9, 15, 23, 45, 47] [69, 115, 141, 207, 235, 345, 423, 705, 1035, 1081, 2115, 3243, 5405, 9729, 16215] [23, 47]) := ⟨by decide +kernel⟩
private def norun_p23_r47_pl : PLift (noRun gaps_p23_r47 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r53 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r53_pl : PLift (seedCheck32 gaps_p23_r53 54855 34 119 46198 53 [1, 3, 5, 9, 15, 23, 45, 53] [69, 115, 159, 207, 265, 345, 477, 795, 1035, 1219, 2385, 3657, 6095, 10971, 18285] [23, 53]) := ⟨by decide +kernel⟩
private def norun_p23_r53_pl : PLift (noRun gaps_p23_r53 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r59 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r59_pl : PLift (seedCheck32 gaps_p23_r59 61065 34 125 51220 59 [1, 3, 5, 9, 15, 23, 45, 59] [69, 115, 177, 207, 295, 345, 531, 885, 1035, 1357, 2655, 4071, 6785, 12213, 20355] [23, 59]) := ⟨by decide +kernel⟩
private def norun_p23_r59_pl : PLift (noRun gaps_p23_r59 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r61 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r61_pl : PLift (seedCheck32 gaps_p23_r61 63135 34 127 52894 61 [1, 3, 5, 9, 15, 23, 45, 61] [69, 115, 183, 207, 305, 345, 549, 915, 1035, 1403, 2745, 4209, 7015, 12627, 21045] [23, 61]) := ⟨by decide +kernel⟩
private def norun_p23_r61_pl : PLift (noRun gaps_p23_r61 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r67 : List ℕ := [2, 7, 11, 22, 34]
private def seed_p23_r67_pl : PLift (seedCheck32 gaps_p23_r67 69345 34 133 57916 67 [1, 3, 5, 9, 15, 23, 45, 67] [69, 115, 201, 207, 335, 345, 603, 1005, 1035, 1541, 3015, 4623, 7705, 13869, 23115] [23, 67]) := ⟨by decide +kernel⟩
private def norun_p23_r67_pl : PLift (noRun gaps_p23_r67 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r71 : List ℕ := [2, 7, 11, 22, 34, 67]
private def seed_p23_r71_pl : PLift (seedCheck32 gaps_p23_r71 73485 67 288 61231 115 [1, 3, 5, 9, 15, 23, 45, 69, 71, 115] [207, 213, 345, 355, 639, 1035, 1065, 1633, 3195, 4899, 8165, 14697, 24495] [23, 71]) := ⟨by decide +kernel⟩
private def norun_p23_r71_pl : PLift (noRun gaps_p23_r71 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r73 : List ℕ := [2, 7, 11, 22, 34, 67]
private def seed_p23_r73_pl : PLift (seedCheck32 gaps_p23_r73 75555 67 290 62905 115 [1, 3, 5, 9, 15, 23, 45, 69, 73, 115] [207, 219, 345, 365, 657, 1035, 1095, 1679, 3285, 5037, 8395, 15111, 25185] [23, 73]) := ⟨by decide +kernel⟩
private def norun_p23_r73_pl : PLift (noRun gaps_p23_r73 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r79 : List ℕ := [2, 7, 11, 22, 34, 67, 182]
private def seed_p23_r79_pl : PLift (seedCheck32 gaps_p23_r79 81765 182 625 67812 237 [1, 3, 5, 9, 15, 23, 45, 69, 79, 115, 207, 237] [345, 395, 711, 1035, 1185, 1817, 3555, 5451, 9085, 16353, 27255] [23, 79]) := ⟨by decide +kernel⟩
private def norun_p23_r79_pl : PLift (noRun gaps_p23_r79 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r83 : List ℕ := [2, 7, 11, 22, 34, 67]
private def seed_p23_r83_pl : PLift (seedCheck32 gaps_p23_r83 85905 67 185 71275 83 [1, 3, 5, 9, 15, 23, 45, 69, 83] [115, 207, 249, 345, 415, 747, 1035, 1245, 1909, 3735, 5727, 9545, 17181, 28635] [23, 83]) := ⟨by decide +kernel⟩
private def norun_p23_r83_pl : PLift (noRun gaps_p23_r83 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r89 : List ℕ := [2, 7, 11, 22, 34, 67]
private def seed_p23_r89_pl : PLift (seedCheck32 gaps_p23_r89 92115 67 191 76297 89 [1, 3, 5, 9, 15, 23, 45, 69, 89] [115, 207, 267, 345, 445, 801, 1035, 1335, 2047, 4005, 6141, 10235, 18423, 30705] [23, 89]) := ⟨by decide +kernel⟩
private def norun_p23_r89_pl : PLift (noRun gaps_p23_r89 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23_r97 : List ℕ := [2, 7, 11, 22, 34, 67]
private def seed_p23_r97_pl : PLift (seedCheck32 gaps_p23_r97 100395 67 199 82993 97 [1, 3, 5, 9, 15, 23, 45, 69, 97] [115, 207, 291, 345, 485, 873, 1035, 1455, 2231, 4365, 6693, 11155, 20079, 33465] [23, 97]) := ⟨by decide +kernel⟩
private def norun_p23_r97_pl : PLift (noRun gaps_p23_r97 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_5_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 8 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_5 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 8 21 = true := bg_o_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_10_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 537795 1067040) 103 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_10 : testOdd (bootStepGen 14535 5 71000000000 6 537795 1067040) 103 39 = true := bg_o_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_11_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 537795 1067040) 193 245 = true) := ⟨by decide +kernel⟩
theorem bg_o_11 : testOdd (bootStepGen 14535 5 71000000000 6 537795 1067040) 193 245 = true := bg_o_11_pl.down
theorem bg_c_12 : testOdd (bootStepGen 14535 5 71000000000 6 537795 1067040) 296 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_10 bg_o_11
theorem bg_eb_9 : bootGen 14535 5 71000000000 7 39 537795 1067040 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_12
theorem bg_h1_8 : (Nat.ble 71000000000 537795 || (bootGen 14535 5 71000000000 7 (37+2)) 537795 1067040) = true := or_right_true bg_eb_9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_13_pl : PLift (powLoop 37 71000000000 (bootGen 14535 5 71000000000 7 (37+2)) 29 537795 1067040 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_13 : powLoop 37 71000000000 (bootGen 14535 5 71000000000 7 (37+2)) 29 537795 1067040 28080 = true := bg_h2_13_pl.down
theorem bg_p37_7 : powLoop 37 71000000000 (bootGen 14535 5 71000000000 7 (37+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_8 bg_h2_13
theorem bg_o_6 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 37 = true := testOdd_one (or_right_true bg_p37_7)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_14_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_14 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 39 = true := bg_o_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_19_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 595935 1179360) 69 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_19 : testOdd (bootStepGen 14535 5 71000000000 6 595935 1179360) 69 43 = true := bg_o_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_20_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 595935 1179360) 150 181 = true) := ⟨by decide +kernel⟩
theorem bg_o_20 : testOdd (bootStepGen 14535 5 71000000000 6 595935 1179360) 150 181 = true := bg_o_20_pl.down
theorem bg_c_21 : testOdd (bootStepGen 14535 5 71000000000 6 595935 1179360) 219 43 = true := testOdd_split_eq (by decide) (by decide) bg_o_19 bg_o_20
theorem bg_eb_18 : bootGen 14535 5 71000000000 7 43 595935 1179360 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_21
theorem bg_h1_17 : (Nat.ble 71000000000 595935 || (bootGen 14535 5 71000000000 7 (41+2)) 595935 1179360) = true := or_right_true bg_eb_18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_22_pl : PLift (powLoop 41 71000000000 (bootGen 14535 5 71000000000 7 (41+2)) 29 595935 1179360 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_22 : powLoop 41 71000000000 (bootGen 14535 5 71000000000 7 (41+2)) 29 595935 1179360 28080 = true := bg_h2_22_pl.down
theorem bg_p41_16 : powLoop 41 71000000000 (bootGen 14535 5 71000000000 7 (41+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_17 bg_h2_22
theorem bg_o_15 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 41 = true := testOdd_one (or_right_true bg_p41_16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_27_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 625005 1235520) 59 45 = true) := ⟨by decide +kernel⟩
theorem bg_o_27 : testOdd (bootStepGen 14535 5 71000000000 6 625005 1235520) 59 45 = true := bg_o_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_28_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 625005 1235520) 136 163 = true) := ⟨by decide +kernel⟩
theorem bg_o_28 : testOdd (bootStepGen 14535 5 71000000000 6 625005 1235520) 136 163 = true := bg_o_28_pl.down
theorem bg_c_29 : testOdd (bootStepGen 14535 5 71000000000 6 625005 1235520) 195 45 = true := testOdd_split_eq (by decide) (by decide) bg_o_27 bg_o_28
theorem bg_eb_26 : bootGen 14535 5 71000000000 7 45 625005 1235520 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_29
theorem bg_h1_25 : (Nat.ble 71000000000 625005 || (bootGen 14535 5 71000000000 7 (43+2)) 625005 1235520) = true := or_right_true bg_eb_26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_30_pl : PLift (powLoop 43 71000000000 (bootGen 14535 5 71000000000 7 (43+2)) 29 625005 1235520 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_30 : powLoop 43 71000000000 (bootGen 14535 5 71000000000 7 (43+2)) 29 625005 1235520 28080 = true := bg_h2_30_pl.down
theorem bg_p43_24 : powLoop 43 71000000000 (bootGen 14535 5 71000000000 7 (43+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_25 bg_h2_30
theorem bg_o_23 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 43 = true := testOdd_one (or_right_true bg_p43_24)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_31_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 45 = true) := ⟨by decide +kernel⟩
theorem bg_o_31 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 45 = true := bg_o_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_36_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 683145 1347840) 50 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_36 : testOdd (bootStepGen 14535 5 71000000000 6 683145 1347840) 50 49 = true := bg_o_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_37_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 683145 1347840) 113 149 = true) := ⟨by decide +kernel⟩
theorem bg_o_37 : testOdd (bootStepGen 14535 5 71000000000 6 683145 1347840) 113 149 = true := bg_o_37_pl.down
theorem bg_c_38 : testOdd (bootStepGen 14535 5 71000000000 6 683145 1347840) 163 49 = true := testOdd_split_eq (by decide) (by decide) bg_o_36 bg_o_37
theorem bg_eb_35 : bootGen 14535 5 71000000000 7 49 683145 1347840 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_38
theorem bg_h1_34 : (Nat.ble 71000000000 683145 || (bootGen 14535 5 71000000000 7 (47+2)) 683145 1347840) = true := or_right_true bg_eb_35
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_39_pl : PLift (powLoop 47 71000000000 (bootGen 14535 5 71000000000 7 (47+2)) 29 683145 1347840 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_39 : powLoop 47 71000000000 (bootGen 14535 5 71000000000 7 (47+2)) 29 683145 1347840 28080 = true := bg_h2_39_pl.down
theorem bg_p47_33 : powLoop 47 71000000000 (bootGen 14535 5 71000000000 7 (47+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_34 bg_h2_39
theorem bg_o_32 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 47 = true := testOdd_one (or_right_true bg_p47_33)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_44_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 712215 1404000) 43 51 = true) := ⟨by decide +kernel⟩
theorem bg_o_44 : testOdd (bootStepGen 14535 5 71000000000 6 712215 1404000) 43 51 = true := bg_o_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_45_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 712215 1404000) 107 137 = true) := ⟨by decide +kernel⟩
theorem bg_o_45 : testOdd (bootStepGen 14535 5 71000000000 6 712215 1404000) 107 137 = true := bg_o_45_pl.down
theorem bg_c_46 : testOdd (bootStepGen 14535 5 71000000000 6 712215 1404000) 150 51 = true := testOdd_split_eq (by decide) (by decide) bg_o_44 bg_o_45
theorem bg_eb_43 : bootGen 14535 5 71000000000 7 51 712215 1404000 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_46
theorem bg_h1_42 : (Nat.ble 71000000000 712215 || (bootGen 14535 5 71000000000 7 (49+2)) 712215 1404000) = true := or_right_true bg_eb_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_47_pl : PLift (powLoop 49 71000000000 (bootGen 14535 5 71000000000 7 (49+2)) 29 712215 1404000 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_47 : powLoop 49 71000000000 (bootGen 14535 5 71000000000 7 (49+2)) 29 712215 1404000 28080 = true := bg_h2_47_pl.down
theorem bg_p49_41 : powLoop 49 71000000000 (bootGen 14535 5 71000000000 7 (49+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_42 bg_h2_47
theorem bg_o_40 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 49 = true := testOdd_one (or_right_true bg_p49_41)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_48_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 51 = true) := ⟨by decide +kernel⟩
theorem bg_o_48 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 51 = true := bg_o_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_53_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 770355 1516320) 48 55 = true) := ⟨by decide +kernel⟩
theorem bg_o_53 : testOdd (bootStepGen 14535 5 71000000000 6 770355 1516320) 48 55 = true := bg_o_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_54_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 770355 1516320) 117 151 = true) := ⟨by decide +kernel⟩
theorem bg_o_54 : testOdd (bootStepGen 14535 5 71000000000 6 770355 1516320) 117 151 = true := bg_o_54_pl.down
theorem bg_c_55 : testOdd (bootStepGen 14535 5 71000000000 6 770355 1516320) 165 55 = true := testOdd_split_eq (by decide) (by decide) bg_o_53 bg_o_54
theorem bg_eb_52 : bootGen 14535 5 71000000000 7 55 770355 1516320 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_55
theorem bg_h1_51 : (Nat.ble 71000000000 770355 || (bootGen 14535 5 71000000000 7 (53+2)) 770355 1516320) = true := or_right_true bg_eb_52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_56_pl : PLift (powLoop 53 71000000000 (bootGen 14535 5 71000000000 7 (53+2)) 29 770355 1516320 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_56 : powLoop 53 71000000000 (bootGen 14535 5 71000000000 7 (53+2)) 29 770355 1516320 28080 = true := bg_h2_56_pl.down
theorem bg_p53_50 : powLoop 53 71000000000 (bootGen 14535 5 71000000000 7 (53+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_51 bg_h2_56
theorem bg_o_49 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 53 = true := testOdd_one (or_right_true bg_p53_50)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_57_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 2 55 = true) := ⟨by decide +kernel⟩
theorem bg_o_57 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 2 55 = true := bg_o_57_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_62_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 857565 1684800) 60 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_62 : testOdd (bootStepGen 14535 5 71000000000 6 857565 1684800) 60 61 = true := bg_o_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_63_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 857565 1684800) 81 181 = true) := ⟨by decide +kernel⟩
theorem bg_o_63 : testOdd (bootStepGen 14535 5 71000000000 6 857565 1684800) 81 181 = true := bg_o_63_pl.down
theorem bg_c_64 : testOdd (bootStepGen 14535 5 71000000000 6 857565 1684800) 141 61 = true := testOdd_split_eq (by decide) (by decide) bg_o_62 bg_o_63
theorem bg_eb_61 : bootGen 14535 5 71000000000 7 61 857565 1684800 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_64
theorem bg_h1_60 : (Nat.ble 71000000000 857565 || (bootGen 14535 5 71000000000 7 (59+2)) 857565 1684800) = true := or_right_true bg_eb_61
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_65_pl : PLift (powLoop 59 71000000000 (bootGen 14535 5 71000000000 7 (59+2)) 29 857565 1684800 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_65 : powLoop 59 71000000000 (bootGen 14535 5 71000000000 7 (59+2)) 29 857565 1684800 28080 = true := bg_h2_65_pl.down
theorem bg_p59_59 : powLoop 59 71000000000 (bootGen 14535 5 71000000000 7 (59+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_60 bg_h2_65
theorem bg_o_58 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 59 = true := testOdd_one (or_right_true bg_p59_59)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_70_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 886635 1740960) 90 63 = true) := ⟨by decide +kernel⟩
theorem bg_o_70 : testOdd (bootStepGen 14535 5 71000000000 6 886635 1740960) 90 63 = true := bg_o_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_71_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 6 886635 1740960) 44 243 = true) := ⟨by decide +kernel⟩
theorem bg_o_71 : testOdd (bootStepGen 14535 5 71000000000 6 886635 1740960) 44 243 = true := bg_o_71_pl.down
theorem bg_c_72 : testOdd (bootStepGen 14535 5 71000000000 6 886635 1740960) 134 63 = true := testOdd_split_eq (by decide) (by decide) bg_o_70 bg_o_71
theorem bg_eb_69 : bootGen 14535 5 71000000000 7 63 886635 1740960 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_72
theorem bg_h1_68 : (Nat.ble 71000000000 886635 || (bootGen 14535 5 71000000000 7 (61+2)) 886635 1740960) = true := or_right_true bg_eb_69
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_73_pl : PLift (powLoop 61 71000000000 (bootGen 14535 5 71000000000 7 (61+2)) 29 886635 1740960 28080 = true) := ⟨by decide +kernel⟩
theorem bg_h2_73 : powLoop 61 71000000000 (bootGen 14535 5 71000000000 7 (61+2)) 29 886635 1740960 28080 = true := bg_h2_73_pl.down
theorem bg_p61_67 : powLoop 61 71000000000 (bootGen 14535 5 71000000000 7 (61+2)) 30 14535 28080 28080 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_68 bg_h2_73
theorem bg_o_66 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 61 = true := testOdd_one (or_right_true bg_p61_67)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_74_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 4 63 = true) := ⟨by decide +kernel⟩
theorem bg_o_74 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 4 63 = true := bg_o_74_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_75_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 71 = true) := ⟨by decide +kernel⟩
theorem bg_o_75 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 71 = true := bg_o_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_76_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 2 73 = true) := ⟨by decide +kernel⟩
theorem bg_o_76 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 2 73 = true := bg_o_76_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_77_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 77 = true) := ⟨by decide +kernel⟩
theorem bg_o_77 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 1 77 = true := bg_o_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_78_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 5 79 = true) := ⟨by decide +kernel⟩
theorem bg_o_78 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 5 79 = true := bg_o_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_79_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 6 89 = true) := ⟨by decide +kernel⟩
theorem bg_o_79 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 6 89 = true := bg_o_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_80_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 13 101 = true) := ⟨by decide +kernel⟩
theorem bg_o_80 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 13 101 = true := bg_o_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_81_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 42 127 = true) := ⟨by decide +kernel⟩
theorem bg_o_81 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 42 127 = true := bg_o_81_pl.down
theorem bg_c_82 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 9 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_5 bg_o_6
theorem bg_c_83 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 10 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_82 bg_o_14
theorem bg_c_84 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 11 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_83 bg_o_15
theorem bg_c_85 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 12 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_84 bg_o_23
theorem bg_c_86 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 13 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_85 bg_o_31
theorem bg_c_87 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 14 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_86 bg_o_32
theorem bg_c_88 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 15 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_87 bg_o_40
theorem bg_c_89 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 16 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_88 bg_o_48
theorem bg_c_90 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 17 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_89 bg_o_49
theorem bg_c_91 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 19 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_90 bg_o_57
theorem bg_c_92 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 20 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_91 bg_o_58
theorem bg_c_93 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 21 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_92 bg_o_66
theorem bg_c_94 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 25 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_93 bg_o_74
theorem bg_c_95 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 26 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_94 bg_o_75
theorem bg_c_96 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 28 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_95 bg_o_76
theorem bg_c_97 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 29 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_96 bg_o_77
theorem bg_c_98 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 34 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_97 bg_o_78
theorem bg_c_99 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 40 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_98 bg_o_79
theorem bg_c_100 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 53 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_99 bg_o_80
theorem bg_c_101 : testOdd (bootStepGen 14535 5 71000000000 7 14535 28080) 95 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_100 bg_o_81
theorem pl_eb_4 : bootGen 14535 5 71000000000 8 21 14535 28080 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_101
theorem pl_h1_3 : (Nat.ble 71000000000 14535 || (bootGen 14535 5 71000000000 8 21) 14535 28080) = true := or_right_true pl_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_105_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 276165 534924) 35 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_105 : testOdd (bootStepGen 14535 5 71000000000 7 276165 534924) 35 21 = true := bg_o_105_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_106_pl : PLift (testOdd (bootStepGen 14535 5 71000000000 7 276165 534924) 51 91 = true) := ⟨by decide +kernel⟩
theorem bg_o_106 : testOdd (bootStepGen 14535 5 71000000000 7 276165 534924) 51 91 = true := bg_o_106_pl.down
theorem bg_c_107 : testOdd (bootStepGen 14535 5 71000000000 7 276165 534924) 86 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_105 bg_o_106
theorem pl_eb_104 : bootGen 14535 5 71000000000 8 21 276165 534924 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_107
theorem pl_h1_103 : (Nat.ble 71000000000 276165 || (bootGen 14535 5 71000000000 8 21) 276165 534924) = true := or_right_true pl_eb_104
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_108_pl : PLift (powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 28 276165 534924 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_108 : powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 28 276165 534924 1404 = true := pl_h2_108_pl.down
theorem pl_h2_102 : powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 29 14535 28080 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_103 pl_h2_108
theorem pl_eb_2 : powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_3 pl_h2_102
theorem pl_h1_1 : (Nat.ble 71000000000 765 || scanBoot_p17_r19 765 1404) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_112_pl : PLift ((Nat.ble 71000000000 247095 || (bootGen 14535 5 71000000000 8 21) 247095 478920) = true) := ⟨by decide +kernel⟩
theorem pl_h1_112 : (Nat.ble 71000000000 247095 || (bootGen 14535 5 71000000000 8 21) 247095 478920) = true := pl_h1_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_113_pl : PLift (powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 29 247095 478920 23946 = true) := ⟨by decide +kernel⟩
theorem pl_h2_113 : powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 29 247095 478920 23946 = true := pl_h2_113_pl.down
theorem pl_eb_111 : powLoop 19 71000000000 (bootGen 14535 5 71000000000 8 21) 30 13005 23946 23946 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_112 pl_h2_113
theorem pl_h1_110 : (Nat.ble 71000000000 13005 || scanBoot_p17_r19 13005 23946) = true := or_right_true pl_eb_111
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_114_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r19 28 13005 23946 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_114 : powLoop 17 71000000000 scanBoot_p17_r19 28 13005 23946 78 = true := pl_h2_114_pl.down
theorem pl_h2_109 : powLoop 17 71000000000 scanBoot_p17_r19 29 765 1404 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_110 pl_h2_114
theorem cert_boot_p17_r19 : powLoop 17 71000000000 scanBoot_p17_r19 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_109
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_119_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_119 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 25 = true := bg_o_119_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_124_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 510255 1010880) 81 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_124 : testOdd (bootStepGen 17595 5 71000000000 6 510255 1010880) 81 31 = true := bg_o_124_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_125_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 510255 1010880) 169 193 = true) := ⟨by decide +kernel⟩
theorem bg_o_125 : testOdd (bootStepGen 17595 5 71000000000 6 510255 1010880) 169 193 = true := bg_o_125_pl.down
theorem bg_c_126 : testOdd (bootStepGen 17595 5 71000000000 6 510255 1010880) 250 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_124 bg_o_125
theorem bg_eb_123 : bootGen 17595 5 71000000000 7 31 510255 1010880 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_126
theorem bg_h1_122 : (Nat.ble 71000000000 510255 || (bootGen 17595 5 71000000000 7 (29+2)) 510255 1010880) = true := or_right_true bg_eb_123
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_127_pl : PLift (powLoop 29 71000000000 (bootGen 17595 5 71000000000 7 (29+2)) 29 510255 1010880 33696 = true) := ⟨by decide +kernel⟩
theorem bg_h2_127 : powLoop 29 71000000000 (bootGen 17595 5 71000000000 7 (29+2)) 29 510255 1010880 33696 = true := bg_h2_127_pl.down
theorem bg_p29_121 : powLoop 29 71000000000 (bootGen 17595 5 71000000000 7 (29+2)) 30 17595 33696 33696 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_122 bg_h2_127
theorem bg_o_120 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 29 = true := testOdd_one (or_right_true bg_p29_121)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_132_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 545445 1078272) 59 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_132 : testOdd (bootStepGen 17595 5 71000000000 6 545445 1078272) 59 33 = true := bg_o_132_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_133_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 545445 1078272) 142 151 = true) := ⟨by decide +kernel⟩
theorem bg_o_133 : testOdd (bootStepGen 17595 5 71000000000 6 545445 1078272) 142 151 = true := bg_o_133_pl.down
theorem bg_c_134 : testOdd (bootStepGen 17595 5 71000000000 6 545445 1078272) 201 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_132 bg_o_133
theorem bg_eb_131 : bootGen 17595 5 71000000000 7 33 545445 1078272 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_134
theorem bg_h1_130 : (Nat.ble 71000000000 545445 || (bootGen 17595 5 71000000000 7 (31+2)) 545445 1078272) = true := or_right_true bg_eb_131
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_135_pl : PLift (powLoop 31 71000000000 (bootGen 17595 5 71000000000 7 (31+2)) 29 545445 1078272 33696 = true) := ⟨by decide +kernel⟩
theorem bg_h2_135 : powLoop 31 71000000000 (bootGen 17595 5 71000000000 7 (31+2)) 29 545445 1078272 33696 = true := bg_h2_135_pl.down
theorem bg_p31_129 : powLoop 31 71000000000 (bootGen 17595 5 71000000000 7 (31+2)) 30 17595 33696 33696 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_130 bg_h2_135
theorem bg_o_128 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 31 = true := testOdd_one (or_right_true bg_p31_129)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_136_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_136 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 33 = true := bg_o_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_141_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 651015 1280448) 49 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_141 : testOdd (bootStepGen 17595 5 71000000000 6 651015 1280448) 49 39 = true := bg_o_141_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_142_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 651015 1280448) 115 137 = true) := ⟨by decide +kernel⟩
theorem bg_o_142 : testOdd (bootStepGen 17595 5 71000000000 6 651015 1280448) 115 137 = true := bg_o_142_pl.down
theorem bg_c_143 : testOdd (bootStepGen 17595 5 71000000000 6 651015 1280448) 164 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_141 bg_o_142
theorem bg_eb_140 : bootGen 17595 5 71000000000 7 39 651015 1280448 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_143
theorem bg_h1_139 : (Nat.ble 71000000000 651015 || (bootGen 17595 5 71000000000 7 (37+2)) 651015 1280448) = true := or_right_true bg_eb_140
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_144_pl : PLift (powLoop 37 71000000000 (bootGen 17595 5 71000000000 7 (37+2)) 29 651015 1280448 33696 = true) := ⟨by decide +kernel⟩
theorem bg_h2_144 : powLoop 37 71000000000 (bootGen 17595 5 71000000000 7 (37+2)) 29 651015 1280448 33696 = true := bg_h2_144_pl.down
theorem bg_p37_138 : powLoop 37 71000000000 (bootGen 17595 5 71000000000 7 (37+2)) 30 17595 33696 33696 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_139 bg_h2_144
theorem bg_o_137 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 37 = true := testOdd_one (or_right_true bg_p37_138)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_145_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_145 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 39 = true := bg_o_145_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_150_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 721395 1415232) 54 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_150 : testOdd (bootStepGen 17595 5 71000000000 6 721395 1415232) 54 43 = true := bg_o_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_151_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 721395 1415232) 84 151 = true) := ⟨by decide +kernel⟩
theorem bg_o_151 : testOdd (bootStepGen 17595 5 71000000000 6 721395 1415232) 84 151 = true := bg_o_151_pl.down
theorem bg_c_152 : testOdd (bootStepGen 17595 5 71000000000 6 721395 1415232) 138 43 = true := testOdd_split_eq (by decide) (by decide) bg_o_150 bg_o_151
theorem bg_eb_149 : bootGen 17595 5 71000000000 7 43 721395 1415232 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_152
theorem bg_h1_148 : (Nat.ble 71000000000 721395 || (bootGen 17595 5 71000000000 7 (41+2)) 721395 1415232) = true := or_right_true bg_eb_149
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_153_pl : PLift (powLoop 41 71000000000 (bootGen 17595 5 71000000000 7 (41+2)) 29 721395 1415232 33696 = true) := ⟨by decide +kernel⟩
theorem bg_h2_153 : powLoop 41 71000000000 (bootGen 17595 5 71000000000 7 (41+2)) 29 721395 1415232 33696 = true := bg_h2_153_pl.down
theorem bg_p41_147 : powLoop 41 71000000000 (bootGen 17595 5 71000000000 7 (41+2)) 30 17595 33696 33696 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_148 bg_h2_153
theorem bg_o_146 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 41 = true := testOdd_one (or_right_true bg_p41_147)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_158_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 756585 1482624) 53 45 = true) := ⟨by decide +kernel⟩
theorem bg_o_158 : testOdd (bootStepGen 17595 5 71000000000 6 756585 1482624) 53 45 = true := bg_o_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_159_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 6 756585 1482624) 75 151 = true) := ⟨by decide +kernel⟩
theorem bg_o_159 : testOdd (bootStepGen 17595 5 71000000000 6 756585 1482624) 75 151 = true := bg_o_159_pl.down
theorem bg_c_160 : testOdd (bootStepGen 17595 5 71000000000 6 756585 1482624) 128 45 = true := testOdd_split_eq (by decide) (by decide) bg_o_158 bg_o_159
theorem bg_eb_157 : bootGen 17595 5 71000000000 7 45 756585 1482624 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_160
theorem bg_h1_156 : (Nat.ble 71000000000 756585 || (bootGen 17595 5 71000000000 7 (43+2)) 756585 1482624) = true := or_right_true bg_eb_157
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_161_pl : PLift (powLoop 43 71000000000 (bootGen 17595 5 71000000000 7 (43+2)) 29 756585 1482624 33696 = true) := ⟨by decide +kernel⟩
theorem bg_h2_161 : powLoop 43 71000000000 (bootGen 17595 5 71000000000 7 (43+2)) 29 756585 1482624 33696 = true := bg_h2_161_pl.down
theorem bg_p43_155 : powLoop 43 71000000000 (bootGen 17595 5 71000000000 7 (43+2)) 30 17595 33696 33696 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_156 bg_h2_161
theorem bg_o_154 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 1 43 = true := testOdd_one (or_right_true bg_p43_155)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_162_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 45 = true) := ⟨by decide +kernel⟩
theorem bg_o_162 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 45 = true := bg_o_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_163_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_163 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 2 49 = true := bg_o_163_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_164_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 3 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_164 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 3 53 = true := bg_o_164_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_165_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 4 59 = true) := ⟨by decide +kernel⟩
theorem bg_o_165 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 4 59 = true := bg_o_165_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_166_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 5 67 = true) := ⟨by decide +kernel⟩
theorem bg_o_166 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 5 67 = true := bg_o_166_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_167_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 12 77 = true) := ⟨by decide +kernel⟩
theorem bg_o_167 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 12 77 = true := bg_o_167_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_168_pl : PLift (testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 34 101 = true) := ⟨by decide +kernel⟩
theorem bg_o_168 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 34 101 = true := bg_o_168_pl.down
theorem bg_c_169 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 3 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_119 bg_o_120
theorem bg_c_170 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 4 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_169 bg_o_128
theorem bg_c_171 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 6 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_170 bg_o_136
theorem bg_c_172 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 7 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_171 bg_o_137
theorem bg_c_173 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 8 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_172 bg_o_145
theorem bg_c_174 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 9 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_173 bg_o_146
theorem bg_c_175 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 10 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_174 bg_o_154
theorem bg_c_176 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 12 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_175 bg_o_162
theorem bg_c_177 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 14 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_176 bg_o_163
theorem bg_c_178 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 17 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_177 bg_o_164
theorem bg_c_179 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 21 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_178 bg_o_165
theorem bg_c_180 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 26 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_179 bg_o_166
theorem bg_c_181 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 38 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_180 bg_o_167
theorem bg_c_182 : testOdd (bootStepGen 17595 5 71000000000 7 17595 33696) 72 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_181 bg_o_168
theorem pl_eb_118 : bootGen 17595 5 71000000000 8 25 17595 33696 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_182
theorem pl_h1_117 : (Nat.ble 71000000000 17595 || (bootGen 17595 5 71000000000 8 25) 17595 33696) = true := or_right_true pl_eb_118
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_183_pl : PLift (powLoop 23 71000000000 (bootGen 17595 5 71000000000 8 25) 29 17595 33696 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_183 : powLoop 23 71000000000 (bootGen 17595 5 71000000000 8 25) 29 17595 33696 1404 = true := pl_h2_183_pl.down
theorem pl_eb_116 : powLoop 23 71000000000 (bootGen 17595 5 71000000000 8 25) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_117 pl_h2_183
theorem pl_h1_115 : (Nat.ble 71000000000 765 || scanBoot_p17_r23 765 1404) = true := or_right_true pl_eb_116
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_185_pl : PLift ((Nat.ble 71000000000 13005 || scanBoot_p17_r23 13005 23946) = true) := ⟨by decide +kernel⟩
theorem pl_h1_185 : (Nat.ble 71000000000 13005 || scanBoot_p17_r23 13005 23946) = true := pl_h1_185_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_186_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r23 28 13005 23946 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_186 : powLoop 17 71000000000 scanBoot_p17_r23 28 13005 23946 78 = true := pl_h2_186_pl.down
theorem pl_h2_184 : powLoop 17 71000000000 scanBoot_p17_r23 29 765 1404 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_185 pl_h2_186
theorem cert_boot_p17_r23 : powLoop 17 71000000000 scanBoot_p17_r23 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_115 pl_h2_184
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_195_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 6 687735 1347840) 53 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_195 : testOdd (bootStepGen 22185 5 71000000000 6 687735 1347840) 53 33 = true := bg_o_195_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_196_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 6 687735 1347840) 81 139 = true) := ⟨by decide +kernel⟩
theorem bg_o_196 : testOdd (bootStepGen 22185 5 71000000000 6 687735 1347840) 81 139 = true := bg_o_196_pl.down
theorem bg_c_197 : testOdd (bootStepGen 22185 5 71000000000 6 687735 1347840) 134 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_195 bg_o_196
theorem bg_eb_194 : bootGen 22185 5 71000000000 7 33 687735 1347840 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_197
theorem bg_h1_193 : (Nat.ble 71000000000 687735 || (bootGen 22185 5 71000000000 7 (31+2)) 687735 1347840) = true := or_right_true bg_eb_194
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_198_pl : PLift (powLoop 31 71000000000 (bootGen 22185 5 71000000000 7 (31+2)) 29 687735 1347840 42120 = true) := ⟨by decide +kernel⟩
theorem bg_h2_198 : powLoop 31 71000000000 (bootGen 22185 5 71000000000 7 (31+2)) 29 687735 1347840 42120 = true := bg_h2_198_pl.down
theorem bg_p31_192 : powLoop 31 71000000000 (bootGen 22185 5 71000000000 7 (31+2)) 30 22185 42120 42120 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_193 bg_h2_198
theorem bg_o_191 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 1 31 = true := testOdd_one (or_right_true bg_p31_192)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_199_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 2 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_199 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 2 33 = true := bg_o_199_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h1_202_pl : PLift ((Nat.ble 71000000000 820845 || (bootGen 22185 5 71000000000 7 (37+2)) 820845 1600560) = true) := ⟨by decide +kernel⟩
theorem bg_h1_202 : (Nat.ble 71000000000 820845 || (bootGen 22185 5 71000000000 7 (37+2)) 820845 1600560) = true := bg_h1_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_203_pl : PLift (powLoop 37 71000000000 (bootGen 22185 5 71000000000 7 (37+2)) 29 820845 1600560 42120 = true) := ⟨by decide +kernel⟩
theorem bg_h2_203 : powLoop 37 71000000000 (bootGen 22185 5 71000000000 7 (37+2)) 29 820845 1600560 42120 = true := bg_h2_203_pl.down
theorem bg_p37_201 : powLoop 37 71000000000 (bootGen 22185 5 71000000000 7 (37+2)) 30 22185 42120 42120 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_202 bg_h2_203
theorem bg_o_200 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 1 37 = true := testOdd_one (or_right_true bg_p37_201)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_204_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 2 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_204 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 2 39 = true := bg_o_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_205_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 3 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_205 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 3 43 = true := bg_o_205_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_206_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 6 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_206 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 6 49 = true := bg_o_206_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_207_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 15 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_207 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 15 61 = true := bg_o_207_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_208_pl : PLift (testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 25 91 = true) := ⟨by decide +kernel⟩
theorem bg_o_208 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 25 91 = true := bg_o_208_pl.down
theorem bg_c_209 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 3 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_191 bg_o_199
theorem bg_c_210 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 4 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_209 bg_o_200
theorem bg_c_211 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 6 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_210 bg_o_204
theorem bg_c_212 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 9 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_211 bg_o_205
theorem bg_c_213 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 15 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_212 bg_o_206
theorem bg_c_214 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 30 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_213 bg_o_207
theorem bg_c_215 : testOdd (bootStepGen 22185 5 71000000000 7 22185 42120) 55 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_214 bg_o_208
theorem pl_eb_190 : bootGen 22185 5 71000000000 8 31 22185 42120 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_215
theorem pl_h1_189 : (Nat.ble 71000000000 22185 || (bootGen 22185 5 71000000000 8 31) 22185 42120) = true := or_right_true pl_eb_190
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_216_pl : PLift (powLoop 29 71000000000 (bootGen 22185 5 71000000000 8 31) 29 22185 42120 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_216 : powLoop 29 71000000000 (bootGen 22185 5 71000000000 8 31) 29 22185 42120 1404 = true := pl_h2_216_pl.down
theorem pl_eb_188 : powLoop 29 71000000000 (bootGen 22185 5 71000000000 8 31) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_189 pl_h2_216
theorem pl_h1_187 : (Nat.ble 71000000000 765 || scanBoot_p17_r29 765 1404) = true := or_right_true pl_eb_188
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_217_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r29 29 765 1404 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_217 : powLoop 17 71000000000 scanBoot_p17_r29 29 765 1404 78 = true := pl_h2_217_pl.down
theorem cert_boot_p17_r29 : powLoop 17 71000000000 scanBoot_p17_r29 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_187 pl_h2_217
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_222_pl : PLift (testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 4 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_222 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 4 33 = true := bg_o_222_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_223_pl : PLift (testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 3 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_223 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 3 41 = true := bg_o_223_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_224_pl : PLift (testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 6 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_224 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 6 47 = true := bg_o_224_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_225_pl : PLift (testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 15 59 = true) := ⟨by decide +kernel⟩
theorem bg_o_225 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 15 59 = true := bg_o_225_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_226_pl : PLift (testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 22 89 = true) := ⟨by decide +kernel⟩
theorem bg_o_226 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 22 89 = true := bg_o_226_pl.down
theorem bg_c_227 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 7 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_222 bg_o_223
theorem bg_c_228 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 13 33 = true := testOdd_split_eq (by decide) (by decide) bg_c_227 bg_o_224
theorem bg_c_229 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 28 33 = true := testOdd_split_eq (by decide) (by decide) bg_c_228 bg_o_225
theorem bg_c_230 : testOdd (bootStepGen 23715 5 71000000000 7 23715 44928) 50 33 = true := testOdd_split_eq (by decide) (by decide) bg_c_229 bg_o_226
theorem pl_eb_221 : bootGen 23715 5 71000000000 8 33 23715 44928 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_230
theorem pl_h1_220 : (Nat.ble 71000000000 23715 || (bootGen 23715 5 71000000000 8 33) 23715 44928) = true := or_right_true pl_eb_221
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_231_pl : PLift (powLoop 31 71000000000 (bootGen 23715 5 71000000000 8 33) 29 23715 44928 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_231 : powLoop 31 71000000000 (bootGen 23715 5 71000000000 8 33) 29 23715 44928 1404 = true := pl_h2_231_pl.down
theorem pl_eb_219 : powLoop 31 71000000000 (bootGen 23715 5 71000000000 8 33) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_220 pl_h2_231
theorem pl_h1_218 : (Nat.ble 71000000000 765 || scanBoot_p17_r31 765 1404) = true := or_right_true pl_eb_219
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_232_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r31 29 765 1404 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_232 : powLoop 17 71000000000 scanBoot_p17_r31 29 765 1404 78 = true := pl_h2_232_pl.down
theorem cert_boot_p17_r31 : powLoop 17 71000000000 scanBoot_p17_r31 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_218 pl_h2_232
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_237_pl : PLift (testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 5 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_237 : testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 5 39 = true := bg_o_237_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_238_pl : PLift (testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 15 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_238 : testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 15 49 = true := bg_o_238_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_239_pl : PLift (testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 24 79 = true) := ⟨by decide +kernel⟩
theorem bg_o_239 : testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 24 79 = true := bg_o_239_pl.down
theorem bg_c_240 : testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 20 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_237 bg_o_238
theorem bg_c_241 : testOdd (bootStepGen 28305 6 78000000000 7 28305 53352) 44 39 = true := testOdd_split_eq (by decide) (by decide) bg_c_240 bg_o_239
theorem pl_eb_236 : bootGen 28305 6 78000000000 8 39 28305 53352 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_241
theorem pl_h1_235 : (Nat.ble 78000000000 28305 || (bootGen 28305 6 78000000000 8 39) 28305 53352) = true := or_right_true pl_eb_236
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_242_pl : PLift (powLoop 37 78000000000 (bootGen 28305 6 78000000000 8 39) 29 28305 53352 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_242 : powLoop 37 78000000000 (bootGen 28305 6 78000000000 8 39) 29 28305 53352 1404 = true := pl_h2_242_pl.down
theorem pl_eb_234 : powLoop 37 78000000000 (bootGen 28305 6 78000000000 8 39) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_235 pl_h2_242
theorem pl_h1_233 : (Nat.ble 78000000000 765 || scanBoot_p17_r37 765 1404) = true := or_right_true pl_eb_234
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_243_pl : PLift (powLoop 17 78000000000 scanBoot_p17_r37 29 765 1404 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_243 : powLoop 17 78000000000 scanBoot_p17_r37 29 765 1404 78 = true := pl_h2_243_pl.down
theorem cert_boot_p17_r37 : powLoop 17 78000000000 scanBoot_p17_r37 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_233 pl_h2_243
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_248_pl : PLift (testOdd (bootStepGen 31365 6 78000000000 7 31365 58968) 9 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_248 : testOdd (bootStepGen 31365 6 78000000000 7 31365 58968) 9 43 = true := bg_o_248_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_249_pl : PLift (testOdd (bootStepGen 31365 6 78000000000 7 31365 58968) 29 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_249 : testOdd (bootStepGen 31365 6 78000000000 7 31365 58968) 29 61 = true := bg_o_249_pl.down
theorem bg_c_250 : testOdd (bootStepGen 31365 6 78000000000 7 31365 58968) 38 43 = true := testOdd_split_eq (by decide) (by decide) bg_o_248 bg_o_249
theorem pl_eb_247 : bootGen 31365 6 78000000000 8 43 31365 58968 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_250
theorem pl_h1_246 : (Nat.ble 78000000000 31365 || (bootGen 31365 6 78000000000 8 43) 31365 58968) = true := or_right_true pl_eb_247
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_251_pl : PLift (powLoop 41 78000000000 (bootGen 31365 6 78000000000 8 43) 29 31365 58968 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_251 : powLoop 41 78000000000 (bootGen 31365 6 78000000000 8 43) 29 31365 58968 1404 = true := pl_h2_251_pl.down
theorem pl_eb_245 : powLoop 41 78000000000 (bootGen 31365 6 78000000000 8 43) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_246 pl_h2_251
theorem pl_h1_244 : (Nat.ble 78000000000 765 || scanBoot_p17_r41 765 1404) = true := or_right_true pl_eb_245
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_252_pl : PLift (powLoop 17 78000000000 scanBoot_p17_r41 29 765 1404 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_252 : powLoop 17 78000000000 scanBoot_p17_r41 29 765 1404 78 = true := pl_h2_252_pl.down
theorem cert_boot_p17_r41 : powLoop 17 78000000000 scanBoot_p17_r41 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_244 pl_h2_252
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_257_pl : PLift (testOdd (bootStepGen 32895 5 71000000000 7 32895 61776) 19 45 = true) := ⟨by decide +kernel⟩
theorem bg_o_257 : testOdd (bootStepGen 32895 5 71000000000 7 32895 61776) 19 45 = true := bg_o_257_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_258_pl : PLift (testOdd (bootStepGen 32895 5 71000000000 7 32895 61776) 18 83 = true) := ⟨by decide +kernel⟩
theorem bg_o_258 : testOdd (bootStepGen 32895 5 71000000000 7 32895 61776) 18 83 = true := bg_o_258_pl.down
theorem bg_c_259 : testOdd (bootStepGen 32895 5 71000000000 7 32895 61776) 37 45 = true := testOdd_split_eq (by decide) (by decide) bg_o_257 bg_o_258
theorem pl_eb_256 : bootGen 32895 5 71000000000 8 45 32895 61776 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_259
theorem pl_h1_255 : (Nat.ble 71000000000 32895 || (bootGen 32895 5 71000000000 8 45) 32895 61776) = true := or_right_true pl_eb_256
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_260_pl : PLift (powLoop 43 71000000000 (bootGen 32895 5 71000000000 8 45) 29 32895 61776 1404 = true) := ⟨by decide +kernel⟩
theorem pl_h2_260 : powLoop 43 71000000000 (bootGen 32895 5 71000000000 8 45) 29 32895 61776 1404 = true := pl_h2_260_pl.down
theorem pl_eb_254 : powLoop 43 71000000000 (bootGen 32895 5 71000000000 8 45) 30 765 1404 1404 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_255 pl_h2_260
theorem pl_h1_253 : (Nat.ble 71000000000 765 || scanBoot_p17_r43 765 1404) = true := or_right_true pl_eb_254
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_261_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r43 29 765 1404 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_261 : powLoop 17 71000000000 scanBoot_p17_r43 29 765 1404 78 = true := pl_h2_261_pl.down
theorem cert_boot_p17_r43 : powLoop 17 71000000000 scanBoot_p17_r43 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_253 pl_h2_261
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_262_pl : PLift ((Nat.ble 71000000000 765 || scanBoot_p17_r47 765 1404) = true) := ⟨by decide +kernel⟩
theorem pl_h1_262 : (Nat.ble 71000000000 765 || scanBoot_p17_r47 765 1404) = true := pl_h1_262_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_263_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r47 29 765 1404 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_263 : powLoop 17 71000000000 scanBoot_p17_r47 29 765 1404 78 = true := pl_h2_263_pl.down
theorem cert_boot_p17_r47 : powLoop 17 71000000000 scanBoot_p17_r47 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_262 pl_h2_263
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r53_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r53 : powLoop 17 71000000000 scanBoot_p17_r53 30 45 78 78 = true := cert_boot_p17_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r59_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r59 : powLoop 17 71000000000 scanBoot_p17_r59 30 45 78 78 = true := cert_boot_p17_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r61_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r61 : powLoop 17 71000000000 scanBoot_p17_r61 30 45 78 78 = true := cert_boot_p17_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r67_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r67 : powLoop 17 71000000000 scanBoot_p17_r67 30 45 78 78 = true := cert_boot_p17_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r71_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r71 : powLoop 17 71000000000 scanBoot_p17_r71 30 45 78 78 = true := cert_boot_p17_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r73_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r73 : powLoop 17 71000000000 scanBoot_p17_r73 30 45 78 78 = true := cert_boot_p17_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r79_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r79 : powLoop 17 71000000000 scanBoot_p17_r79 30 45 78 78 = true := cert_boot_p17_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r83_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r83 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r83 : powLoop 17 71000000000 scanBoot_p17_r83 30 45 78 78 = true := cert_boot_p17_r83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r89_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r89 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r89 : powLoop 17 71000000000 scanBoot_p17_r89 30 45 78 78 = true := cert_boot_p17_r89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r97_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r97 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r97 : powLoop 17 71000000000 scanBoot_p17_r97 30 45 78 78 = true := cert_boot_p17_r97_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r101_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r101 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r101 : powLoop 17 71000000000 scanBoot_p17_r101 30 45 78 78 = true := cert_boot_p17_r101_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p17_r103_pl : PLift (powLoop 17 71000000000 scanBoot_p17_r103 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p17_r103 : powLoop 17 71000000000 scanBoot_p17_r103 30 45 78 78 = true := cert_boot_p17_r103_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_268_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_268 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 25 = true := bg_o_268_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_273_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 6 570285 1123200) 39 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_273 : testOdd (bootStepGen 19665 5 71000000000 6 570285 1123200) 39 31 = true := bg_o_273_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_274_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 6 570285 1123200) 144 109 = true) := ⟨by decide +kernel⟩
theorem bg_o_274 : testOdd (bootStepGen 19665 5 71000000000 6 570285 1123200) 144 109 = true := bg_o_274_pl.down
theorem bg_c_275 : testOdd (bootStepGen 19665 5 71000000000 6 570285 1123200) 183 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_273 bg_o_274
theorem bg_eb_272 : bootGen 19665 5 71000000000 7 31 570285 1123200 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_275
theorem bg_h1_271 : (Nat.ble 71000000000 570285 || (bootGen 19665 5 71000000000 7 (29+2)) 570285 1123200) = true := or_right_true bg_eb_272
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_276_pl : PLift (powLoop 29 71000000000 (bootGen 19665 5 71000000000 7 (29+2)) 29 570285 1123200 37440 = true) := ⟨by decide +kernel⟩
theorem bg_h2_276 : powLoop 29 71000000000 (bootGen 19665 5 71000000000 7 (29+2)) 29 570285 1123200 37440 = true := bg_h2_276_pl.down
theorem bg_p29_270 : powLoop 29 71000000000 (bootGen 19665 5 71000000000 7 (29+2)) 30 19665 37440 37440 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_271 bg_h2_276
theorem bg_o_269 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 1 29 = true := testOdd_one (or_right_true bg_p29_270)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_281_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 6 609615 1198080) 49 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_281 : testOdd (bootStepGen 19665 5 71000000000 6 609615 1198080) 49 33 = true := bg_o_281_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_282_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 6 609615 1198080) 109 131 = true) := ⟨by decide +kernel⟩
theorem bg_o_282 : testOdd (bootStepGen 19665 5 71000000000 6 609615 1198080) 109 131 = true := bg_o_282_pl.down
theorem bg_c_283 : testOdd (bootStepGen 19665 5 71000000000 6 609615 1198080) 158 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_281 bg_o_282
theorem bg_eb_280 : bootGen 19665 5 71000000000 7 33 609615 1198080 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_283
theorem bg_h1_279 : (Nat.ble 71000000000 609615 || (bootGen 19665 5 71000000000 7 (31+2)) 609615 1198080) = true := or_right_true bg_eb_280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_284_pl : PLift (powLoop 31 71000000000 (bootGen 19665 5 71000000000 7 (31+2)) 29 609615 1198080 37440 = true) := ⟨by decide +kernel⟩
theorem bg_h2_284 : powLoop 31 71000000000 (bootGen 19665 5 71000000000 7 (31+2)) 29 609615 1198080 37440 = true := bg_h2_284_pl.down
theorem bg_p31_278 : powLoop 31 71000000000 (bootGen 19665 5 71000000000 7 (31+2)) 30 19665 37440 37440 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_279 bg_h2_284
theorem bg_o_277 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 1 31 = true := testOdd_one (or_right_true bg_p31_278)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_285_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_285 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 33 = true := bg_o_285_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_290_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 6 727605 1422720) 70 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_290 : testOdd (bootStepGen 19665 5 71000000000 6 727605 1422720) 70 39 = true := bg_o_290_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_291_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 6 727605 1422720) 46 179 = true) := ⟨by decide +kernel⟩
theorem bg_o_291 : testOdd (bootStepGen 19665 5 71000000000 6 727605 1422720) 46 179 = true := bg_o_291_pl.down
theorem bg_c_292 : testOdd (bootStepGen 19665 5 71000000000 6 727605 1422720) 116 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_290 bg_o_291
theorem bg_eb_289 : bootGen 19665 5 71000000000 7 39 727605 1422720 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_292
theorem bg_h1_288 : (Nat.ble 71000000000 727605 || (bootGen 19665 5 71000000000 7 (37+2)) 727605 1422720) = true := or_right_true bg_eb_289
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_293_pl : PLift (powLoop 37 71000000000 (bootGen 19665 5 71000000000 7 (37+2)) 29 727605 1422720 37440 = true) := ⟨by decide +kernel⟩
theorem bg_h2_293 : powLoop 37 71000000000 (bootGen 19665 5 71000000000 7 (37+2)) 29 727605 1422720 37440 = true := bg_h2_293_pl.down
theorem bg_p37_287 : powLoop 37 71000000000 (bootGen 19665 5 71000000000 7 (37+2)) 30 19665 37440 37440 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_288 bg_h2_293
theorem bg_o_286 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 1 37 = true := testOdd_one (or_right_true bg_p37_287)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_294_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_294 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 39 = true := bg_o_294_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_295_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_295 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 2 43 = true := bg_o_295_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_296_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 3 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_296 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 3 47 = true := bg_o_296_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_297_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 7 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_297 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 7 53 = true := bg_o_297_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_298_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 12 67 = true) := ⟨by decide +kernel⟩
theorem bg_o_298 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 12 67 = true := bg_o_298_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_299_pl : PLift (testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 28 91 = true) := ⟨by decide +kernel⟩
theorem bg_o_299 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 28 91 = true := bg_o_299_pl.down
theorem bg_c_300 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 3 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_268 bg_o_269
theorem bg_c_301 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 4 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_300 bg_o_277
theorem bg_c_302 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 6 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_301 bg_o_285
theorem bg_c_303 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 7 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_302 bg_o_286
theorem bg_c_304 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 9 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_303 bg_o_294
theorem bg_c_305 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 11 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_304 bg_o_295
theorem bg_c_306 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 14 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_305 bg_o_296
theorem bg_c_307 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 21 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_306 bg_o_297
theorem bg_c_308 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 33 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_307 bg_o_298
theorem bg_c_309 : testOdd (bootStepGen 19665 5 71000000000 7 19665 37440) 61 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_308 bg_o_299
theorem pl_eb_267 : bootGen 19665 5 71000000000 8 25 19665 37440 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_309
theorem pl_h1_266 : (Nat.ble 71000000000 19665 || (bootGen 19665 5 71000000000 8 25) 19665 37440) = true := or_right_true pl_eb_267
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_310_pl : PLift (powLoop 23 71000000000 (bootGen 19665 5 71000000000 8 25) 29 19665 37440 1560 = true) := ⟨by decide +kernel⟩
theorem pl_h2_310 : powLoop 23 71000000000 (bootGen 19665 5 71000000000 8 25) 29 19665 37440 1560 = true := pl_h2_310_pl.down
theorem pl_eb_265 : powLoop 23 71000000000 (bootGen 19665 5 71000000000 8 25) 30 855 1560 1560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_266 pl_h2_310
theorem pl_h1_264 : (Nat.ble 71000000000 855 || scanBoot_p19_r23 855 1560) = true := or_right_true pl_eb_265
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_311_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r23 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_311 : powLoop 19 71000000000 scanBoot_p19_r23 29 855 1560 78 = true := pl_h2_311_pl.down
theorem cert_boot_p19_r23 : powLoop 19 71000000000 scanBoot_p19_r23 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_264 pl_h2_311
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_316_pl : PLift (testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 3 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_316 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 3 31 = true := bg_o_316_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_317_pl : PLift (testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 3 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_317 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 3 37 = true := bg_o_317_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_318_pl : PLift (testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 5 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_318 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 5 43 = true := bg_o_318_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_319_pl : PLift (testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 22 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_319 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 22 53 = true := bg_o_319_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_320_pl : PLift (testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 15 97 = true) := ⟨by decide +kernel⟩
theorem bg_o_320 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 15 97 = true := bg_o_320_pl.down
theorem bg_c_321 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 6 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_316 bg_o_317
theorem bg_c_322 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 11 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_321 bg_o_318
theorem bg_c_323 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 33 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_322 bg_o_319
theorem bg_c_324 : testOdd (bootStepGen 24795 5 71000000000 7 24795 46800) 48 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_323 bg_o_320
theorem pl_eb_315 : bootGen 24795 5 71000000000 8 31 24795 46800 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_324
theorem pl_h1_314 : (Nat.ble 71000000000 24795 || (bootGen 24795 5 71000000000 8 31) 24795 46800) = true := or_right_true pl_eb_315
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_325_pl : PLift (powLoop 29 71000000000 (bootGen 24795 5 71000000000 8 31) 29 24795 46800 1560 = true) := ⟨by decide +kernel⟩
theorem pl_h2_325 : powLoop 29 71000000000 (bootGen 24795 5 71000000000 8 31) 29 24795 46800 1560 = true := pl_h2_325_pl.down
theorem pl_eb_313 : powLoop 29 71000000000 (bootGen 24795 5 71000000000 8 31) 30 855 1560 1560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_314 pl_h2_325
theorem pl_h1_312 : (Nat.ble 71000000000 855 || scanBoot_p19_r29 855 1560) = true := or_right_true pl_eb_313
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_326_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r29 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_326 : powLoop 19 71000000000 scanBoot_p19_r29 29 855 1560 78 = true := pl_h2_326_pl.down
theorem cert_boot_p19_r29 : powLoop 19 71000000000 scanBoot_p19_r29 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_312 pl_h2_326
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_331_pl : PLift (testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 5 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_331 : testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 5 33 = true := bg_o_331_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_332_pl : PLift (testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 8 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_332 : testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 8 43 = true := bg_o_332_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_333_pl : PLift (testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 34 59 = true) := ⟨by decide +kernel⟩
theorem bg_o_333 : testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 34 59 = true := bg_o_333_pl.down
theorem bg_c_334 : testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 13 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_331 bg_o_332
theorem bg_c_335 : testOdd (bootStepGen 26505 5 71000000000 7 26505 49920) 47 33 = true := testOdd_split_eq (by decide) (by decide) bg_c_334 bg_o_333
theorem pl_eb_330 : bootGen 26505 5 71000000000 8 33 26505 49920 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_335
theorem pl_h1_329 : (Nat.ble 71000000000 26505 || (bootGen 26505 5 71000000000 8 33) 26505 49920) = true := or_right_true pl_eb_330
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_336_pl : PLift (powLoop 31 71000000000 (bootGen 26505 5 71000000000 8 33) 29 26505 49920 1560 = true) := ⟨by decide +kernel⟩
theorem pl_h2_336 : powLoop 31 71000000000 (bootGen 26505 5 71000000000 8 33) 29 26505 49920 1560 = true := pl_h2_336_pl.down
theorem pl_eb_328 : powLoop 31 71000000000 (bootGen 26505 5 71000000000 8 33) 30 855 1560 1560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_329 pl_h2_336
theorem pl_h1_327 : (Nat.ble 71000000000 855 || scanBoot_p19_r31 855 1560) = true := or_right_true pl_eb_328
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_337_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r31 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_337 : powLoop 19 71000000000 scanBoot_p19_r31 29 855 1560 78 = true := pl_h2_337_pl.down
theorem cert_boot_p19_r31 : powLoop 19 71000000000 scanBoot_p19_r31 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_327 pl_h2_337
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_342_pl : PLift (testOdd (bootStepGen 31635 5 71000000000 7 31635 59280) 10 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_342 : testOdd (bootStepGen 31635 5 71000000000 7 31635 59280) 10 39 = true := bg_o_342_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_343_pl : PLift (testOdd (bootStepGen 31635 5 71000000000 7 31635 59280) 35 59 = true) := ⟨by decide +kernel⟩
theorem bg_o_343 : testOdd (bootStepGen 31635 5 71000000000 7 31635 59280) 35 59 = true := bg_o_343_pl.down
theorem bg_c_344 : testOdd (bootStepGen 31635 5 71000000000 7 31635 59280) 45 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_342 bg_o_343
theorem pl_eb_341 : bootGen 31635 5 71000000000 8 39 31635 59280 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_344
theorem pl_h1_340 : (Nat.ble 71000000000 31635 || (bootGen 31635 5 71000000000 8 39) 31635 59280) = true := or_right_true pl_eb_341
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_345_pl : PLift (powLoop 37 71000000000 (bootGen 31635 5 71000000000 8 39) 29 31635 59280 1560 = true) := ⟨by decide +kernel⟩
theorem pl_h2_345 : powLoop 37 71000000000 (bootGen 31635 5 71000000000 8 39) 29 31635 59280 1560 = true := pl_h2_345_pl.down
theorem pl_eb_339 : powLoop 37 71000000000 (bootGen 31635 5 71000000000 8 39) 30 855 1560 1560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_340 pl_h2_345
theorem pl_h1_338 : (Nat.ble 71000000000 855 || scanBoot_p19_r37 855 1560) = true := or_right_true pl_eb_339
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_346_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r37 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_346 : powLoop 19 71000000000 scanBoot_p19_r37 29 855 1560 78 = true := pl_h2_346_pl.down
theorem cert_boot_p19_r37 : powLoop 19 71000000000 scanBoot_p19_r37 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_338 pl_h2_346
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_351_pl : PLift (testOdd (bootStepGen 35055 5 71000000000 7 35055 65520) 15 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_351 : testOdd (bootStepGen 35055 5 71000000000 7 35055 65520) 15 43 = true := bg_o_351_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_352_pl : PLift (testOdd (bootStepGen 35055 5 71000000000 7 35055 65520) 28 73 = true) := ⟨by decide +kernel⟩
theorem bg_o_352 : testOdd (bootStepGen 35055 5 71000000000 7 35055 65520) 28 73 = true := bg_o_352_pl.down
theorem bg_c_353 : testOdd (bootStepGen 35055 5 71000000000 7 35055 65520) 43 43 = true := testOdd_split_eq (by decide) (by decide) bg_o_351 bg_o_352
theorem pl_eb_350 : bootGen 35055 5 71000000000 8 43 35055 65520 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_353
theorem pl_h1_349 : (Nat.ble 71000000000 35055 || (bootGen 35055 5 71000000000 8 43) 35055 65520) = true := or_right_true pl_eb_350
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_354_pl : PLift (powLoop 41 71000000000 (bootGen 35055 5 71000000000 8 43) 29 35055 65520 1560 = true) := ⟨by decide +kernel⟩
theorem pl_h2_354 : powLoop 41 71000000000 (bootGen 35055 5 71000000000 8 43) 29 35055 65520 1560 = true := pl_h2_354_pl.down
theorem pl_eb_348 : powLoop 41 71000000000 (bootGen 35055 5 71000000000 8 43) 30 855 1560 1560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_349 pl_h2_354
theorem pl_h1_347 : (Nat.ble 71000000000 855 || scanBoot_p19_r41 855 1560) = true := or_right_true pl_eb_348
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_355_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r41 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_355 : powLoop 19 71000000000 scanBoot_p19_r41 29 855 1560 78 = true := pl_h2_355_pl.down
theorem cert_boot_p19_r41 : powLoop 19 71000000000 scanBoot_p19_r41 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_347 pl_h2_355
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_360_pl : PLift (testOdd (bootStepGen 36765 5 71000000000 7 36765 68640) 26 45 = true) := ⟨by decide +kernel⟩
theorem bg_o_360 : testOdd (bootStepGen 36765 5 71000000000 7 36765 68640) 26 45 = true := bg_o_360_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_361_pl : PLift (testOdd (bootStepGen 36765 5 71000000000 7 36765 68640) 16 97 = true) := ⟨by decide +kernel⟩
theorem bg_o_361 : testOdd (bootStepGen 36765 5 71000000000 7 36765 68640) 16 97 = true := bg_o_361_pl.down
theorem bg_c_362 : testOdd (bootStepGen 36765 5 71000000000 7 36765 68640) 42 45 = true := testOdd_split_eq (by decide) (by decide) bg_o_360 bg_o_361
theorem pl_eb_359 : bootGen 36765 5 71000000000 8 45 36765 68640 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_362
theorem pl_h1_358 : (Nat.ble 71000000000 36765 || (bootGen 36765 5 71000000000 8 45) 36765 68640) = true := or_right_true pl_eb_359
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_363_pl : PLift (powLoop 43 71000000000 (bootGen 36765 5 71000000000 8 45) 29 36765 68640 1560 = true) := ⟨by decide +kernel⟩
theorem pl_h2_363 : powLoop 43 71000000000 (bootGen 36765 5 71000000000 8 45) 29 36765 68640 1560 = true := pl_h2_363_pl.down
theorem pl_eb_357 : powLoop 43 71000000000 (bootGen 36765 5 71000000000 8 45) 30 855 1560 1560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_358 pl_h2_363
theorem pl_h1_356 : (Nat.ble 71000000000 855 || scanBoot_p19_r43 855 1560) = true := or_right_true pl_eb_357
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_364_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r43 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_364 : powLoop 19 71000000000 scanBoot_p19_r43 29 855 1560 78 = true := pl_h2_364_pl.down
theorem cert_boot_p19_r43 : powLoop 19 71000000000 scanBoot_p19_r43 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_356 pl_h2_364
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_365_pl : PLift ((Nat.ble 71000000000 855 || scanBoot_p19_r47 855 1560) = true) := ⟨by decide +kernel⟩
theorem pl_h1_365 : (Nat.ble 71000000000 855 || scanBoot_p19_r47 855 1560) = true := pl_h1_365_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_366_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r47 29 855 1560 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_366 : powLoop 19 71000000000 scanBoot_p19_r47 29 855 1560 78 = true := pl_h2_366_pl.down
theorem cert_boot_p19_r47 : powLoop 19 71000000000 scanBoot_p19_r47 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_365 pl_h2_366
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r53_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r53 : powLoop 19 71000000000 scanBoot_p19_r53 30 45 78 78 = true := cert_boot_p19_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r59_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r59 : powLoop 19 71000000000 scanBoot_p19_r59 30 45 78 78 = true := cert_boot_p19_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r61_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r61 : powLoop 19 71000000000 scanBoot_p19_r61 30 45 78 78 = true := cert_boot_p19_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r67_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r67 : powLoop 19 71000000000 scanBoot_p19_r67 30 45 78 78 = true := cert_boot_p19_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r71_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r71 : powLoop 19 71000000000 scanBoot_p19_r71 30 45 78 78 = true := cert_boot_p19_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r73_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r73 : powLoop 19 71000000000 scanBoot_p19_r73 30 45 78 78 = true := cert_boot_p19_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r79_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r79 : powLoop 19 71000000000 scanBoot_p19_r79 30 45 78 78 = true := cert_boot_p19_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r83_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r83 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r83 : powLoop 19 71000000000 scanBoot_p19_r83 30 45 78 78 = true := cert_boot_p19_r83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r89_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r89 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r89 : powLoop 19 71000000000 scanBoot_p19_r89 30 45 78 78 = true := cert_boot_p19_r89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r97_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r97 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r97 : powLoop 19 71000000000 scanBoot_p19_r97 30 45 78 78 = true := cert_boot_p19_r97_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r101_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r101 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r101 : powLoop 19 71000000000 scanBoot_p19_r101 30 45 78 78 = true := cert_boot_p19_r101_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r103_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r103 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r103 : powLoop 19 71000000000 scanBoot_p19_r103 30 45 78 78 = true := cert_boot_p19_r103_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p19_r107_pl : PLift (powLoop 19 71000000000 scanBoot_p19_r107 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p19_r107 : powLoop 19 71000000000 scanBoot_p19_r107 30 45 78 78 = true := cert_boot_p19_r107_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_371_pl : PLift (testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 5 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_371 : testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 5 31 = true := bg_o_371_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_372_pl : PLift (testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 10 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_372 : testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 10 41 = true := bg_o_372_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_373_pl : PLift (testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 34 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_373 : testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 34 61 = true := bg_o_373_pl.down
theorem bg_c_374 : testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 15 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_371 bg_o_372
theorem bg_c_375 : testOdd (bootStepGen 30015 5 71000000000 7 30015 56160) 49 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_374 bg_o_373
theorem pl_eb_370 : bootGen 30015 5 71000000000 8 31 30015 56160 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_375
theorem pl_h1_369 : (Nat.ble 71000000000 30015 || (bootGen 30015 5 71000000000 8 31) 30015 56160) = true := or_right_true pl_eb_370
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_376_pl : PLift (powLoop 29 71000000000 (bootGen 30015 5 71000000000 8 31) 29 30015 56160 1872 = true) := ⟨by decide +kernel⟩
theorem pl_h2_376 : powLoop 29 71000000000 (bootGen 30015 5 71000000000 8 31) 29 30015 56160 1872 = true := pl_h2_376_pl.down
theorem pl_eb_368 : powLoop 29 71000000000 (bootGen 30015 5 71000000000 8 31) 30 1035 1872 1872 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_369 pl_h2_376
theorem pl_h1_367 : (Nat.ble 71000000000 1035 || scanBoot_p23_r29 1035 1872) = true := or_right_true pl_eb_368
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_377_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r29 29 1035 1872 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_377 : powLoop 23 71000000000 scanBoot_p23_r29 29 1035 1872 78 = true := pl_h2_377_pl.down
theorem cert_boot_p23_r29 : powLoop 23 71000000000 scanBoot_p23_r29 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_367 pl_h2_377
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_382_pl : PLift (testOdd (bootStepGen 32085 5 71000000000 7 32085 59904) 10 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_382 : testOdd (bootStepGen 32085 5 71000000000 7 32085 59904) 10 33 = true := bg_o_382_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_383_pl : PLift (testOdd (bootStepGen 32085 5 71000000000 7 32085 59904) 38 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_383 : testOdd (bootStepGen 32085 5 71000000000 7 32085 59904) 38 53 = true := bg_o_383_pl.down
theorem bg_c_384 : testOdd (bootStepGen 32085 5 71000000000 7 32085 59904) 48 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_382 bg_o_383
theorem pl_eb_381 : bootGen 32085 5 71000000000 8 33 32085 59904 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_384
theorem pl_h1_380 : (Nat.ble 71000000000 32085 || (bootGen 32085 5 71000000000 8 33) 32085 59904) = true := or_right_true pl_eb_381
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_385_pl : PLift (powLoop 31 71000000000 (bootGen 32085 5 71000000000 8 33) 29 32085 59904 1872 = true) := ⟨by decide +kernel⟩
theorem pl_h2_385 : powLoop 31 71000000000 (bootGen 32085 5 71000000000 8 33) 29 32085 59904 1872 = true := pl_h2_385_pl.down
theorem pl_eb_379 : powLoop 31 71000000000 (bootGen 32085 5 71000000000 8 33) 30 1035 1872 1872 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_380 pl_h2_385
theorem pl_h1_378 : (Nat.ble 71000000000 1035 || scanBoot_p23_r31 1035 1872) = true := or_right_true pl_eb_379
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_386_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r31 29 1035 1872 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_386 : powLoop 23 71000000000 scanBoot_p23_r31 29 1035 1872 78 = true := pl_h2_386_pl.down
theorem cert_boot_p23_r31 : powLoop 23 71000000000 scanBoot_p23_r31 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_378 pl_h2_386
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_391_pl : PLift (testOdd (bootStepGen 38295 5 71000000000 7 38295 71136) 16 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_391 : testOdd (bootStepGen 38295 5 71000000000 7 38295 71136) 16 39 = true := bg_o_391_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_392_pl : PLift (testOdd (bootStepGen 38295 5 71000000000 7 38295 71136) 25 71 = true) := ⟨by decide +kernel⟩
theorem bg_o_392 : testOdd (bootStepGen 38295 5 71000000000 7 38295 71136) 25 71 = true := bg_o_392_pl.down
theorem bg_c_393 : testOdd (bootStepGen 38295 5 71000000000 7 38295 71136) 41 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_391 bg_o_392
theorem pl_eb_390 : bootGen 38295 5 71000000000 8 39 38295 71136 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_393
theorem pl_h1_389 : (Nat.ble 71000000000 38295 || (bootGen 38295 5 71000000000 8 39) 38295 71136) = true := or_right_true pl_eb_390
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_394_pl : PLift (powLoop 37 71000000000 (bootGen 38295 5 71000000000 8 39) 29 38295 71136 1872 = true) := ⟨by decide +kernel⟩
theorem pl_h2_394 : powLoop 37 71000000000 (bootGen 38295 5 71000000000 8 39) 29 38295 71136 1872 = true := pl_h2_394_pl.down
theorem pl_eb_388 : powLoop 37 71000000000 (bootGen 38295 5 71000000000 8 39) 30 1035 1872 1872 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_389 pl_h2_394
theorem pl_h1_387 : (Nat.ble 71000000000 1035 || scanBoot_p23_r37 1035 1872) = true := or_right_true pl_eb_388
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_395_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r37 29 1035 1872 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_395 : powLoop 23 71000000000 scanBoot_p23_r37 29 1035 1872 78 = true := pl_h2_395_pl.down
theorem cert_boot_p23_r37 : powLoop 23 71000000000 scanBoot_p23_r37 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_387 pl_h2_395
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_398_pl : PLift ((Nat.ble 71000000000 42435 || (bootGen 42435 5 71000000000 8 43) 42435 78624) = true) := ⟨by decide +kernel⟩
theorem pl_h1_398 : (Nat.ble 71000000000 42435 || (bootGen 42435 5 71000000000 8 43) 42435 78624) = true := pl_h1_398_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_399_pl : PLift (powLoop 41 71000000000 (bootGen 42435 5 71000000000 8 43) 29 42435 78624 1872 = true) := ⟨by decide +kernel⟩
theorem pl_h2_399 : powLoop 41 71000000000 (bootGen 42435 5 71000000000 8 43) 29 42435 78624 1872 = true := pl_h2_399_pl.down
theorem pl_eb_397 : powLoop 41 71000000000 (bootGen 42435 5 71000000000 8 43) 30 1035 1872 1872 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_398 pl_h2_399
theorem pl_h1_396 : (Nat.ble 71000000000 1035 || scanBoot_p23_r41 1035 1872) = true := or_right_true pl_eb_397
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_400_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r41 29 1035 1872 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_400 : powLoop 23 71000000000 scanBoot_p23_r41 29 1035 1872 78 = true := pl_h2_400_pl.down
theorem cert_boot_p23_r41 : powLoop 23 71000000000 scanBoot_p23_r41 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_396 pl_h2_400
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r43_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r43 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r43 : powLoop 23 71000000000 scanBoot_p23_r43 30 45 78 78 = true := cert_boot_p23_r43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r47_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r47 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r47 : powLoop 23 71000000000 scanBoot_p23_r47 30 45 78 78 = true := cert_boot_p23_r47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r53_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r53 : powLoop 23 71000000000 scanBoot_p23_r53 30 45 78 78 = true := cert_boot_p23_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r59_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r59 : powLoop 23 71000000000 scanBoot_p23_r59 30 45 78 78 = true := cert_boot_p23_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r61_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r61 : powLoop 23 71000000000 scanBoot_p23_r61 30 45 78 78 = true := cert_boot_p23_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r67_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r67 : powLoop 23 71000000000 scanBoot_p23_r67 30 45 78 78 = true := cert_boot_p23_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r71_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r71 : powLoop 23 71000000000 scanBoot_p23_r71 30 45 78 78 = true := cert_boot_p23_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r73_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r73 : powLoop 23 71000000000 scanBoot_p23_r73 30 45 78 78 = true := cert_boot_p23_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r79_pl : PLift (powLoop 23 90000000000 scanBoot_p23_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r79 : powLoop 23 90000000000 scanBoot_p23_r79 30 45 78 78 = true := cert_boot_p23_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r83_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r83 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r83 : powLoop 23 71000000000 scanBoot_p23_r83 30 45 78 78 = true := cert_boot_p23_r83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r89_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r89 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r89 : powLoop 23 71000000000 scanBoot_p23_r89 30 45 78 78 = true := cert_boot_p23_r89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p23_r97_pl : PLift (powLoop 23 71000000000 scanBoot_p23_r97 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p23_r97 : powLoop 23 71000000000 scanBoot_p23_r97 30 45 78 78 = true := cert_boot_p23_r97_pl.down

theorem solve_H1_pair {p r e f : ℕ} {ys : Coordinates} {gaps : List ℕ}
    {g v_lo r_len minM mult capB mr k n_cov last : ℕ} {L D : List ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hp17 : 17 ≤ p)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : mr ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * p^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * p^e * r^f * number ys) < 78 * powerSum p e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * p^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)) ≤ 45 * p^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)))
    (hminM : minM = 45 * p * r)
    (hcap : mult * 10^21 ≤ capB * capB)
    (hcap_le : capB ≤ 10^21)
    (hfuel : capB ≤ 45 * p * r * 9^8)
    (hseed : seedCheck32 gaps (45 * p * r) g k n_cov last L D [p, r])
    (hnr : noRun gaps r_len = true)
    (hvlo : g < v_lo * (r + 2))
    (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (hminM_le : minM ≤ capB)
    (hsafep : 3 * ((g + 9) * p) ≤ 2 * (45 * p * r))
    (hsafer : 3 * ((g + 9) * r) ≤ 2 * (45 * p * r))
    (hboot : powers p capB 45 78 (fun m s => powers r capB m s (bootGen minM mult capB 8 (r + 2))) = true)
    (hwalk : ∀ z ∈ gaps, 2 ∣ z → 3 ∣ z →
      powers p 1000000000000000000000 45 78 (fun m s => powers r 1000000000000000000000 m s (walk z 12 mr (r + 2))) = true) :
    ∃ T ⊆ (45 * p^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys) := by
  have hp_pos : 0 < p := hp.pos
  have hr_pos : 0 < r := hr.pos
  have hpr2 : p + 2 ≤ r := by
    obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (by omega)
    omega
  obtain ⟨hgb, hcov, hle, hbk⟩ := seed_to_cov hseed
  have hbase : Scaled32 gaps (45 * p * r) := ⟨n_cov, hle, hcov⟩
  have sp := lift_powers32 (dvd_refl _) (by positivity) hbase hp
    (small_reserve_gen hgb hp (hbk p (by simp)) hsafep) (e - 1)
  have sr := lift_powers32 (dvd_mul_right (45 * p * r) (p^(e - 1))) (by positivity) sp hr
    (small_reserve_gen hgb hr (hbk r (by simp)) hsafer) (f - 1)
  have hsc0 : Scaled32 gaps (45 * p^e * r^f) := by
    have ep' : p^e = p * p^(e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    have fr' : r^f = r * r^(f - 1) := by rw [← pow_succ', show f - 1 + 1 = f by omega]
    rw [ep', fr']; convert sr using 1; ring
  have hmp : 0 < 45 * p^e * r^f := by positivity
  have hpref : Prefix (r + 2) (45 * p^e * r^f) (78 * powerSum p e * powerSum r f) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have hp' := h5.extend (j := e) (by omega : 5 + 2 ≤ p) hp
    have hr' := hp'.extend (j := f) hpr2 hr
    simpa only [one_mul, show (3^2 * 5^1 : ℕ) = 45 by decide, show powerSum 3 2 * powerSum 5 1 = 78 by decide] using hr'
  have hfuel_m : capB ≤ 45 * p^e * r^f * 9^8 := by
    have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
    have hrf : r ≤ r^f := Nat.le_self_pow (by omega) r
    have h1 : 45 * p * r ≤ 45 * p^e * r^f := Nat.mul_le_mul (Nat.mul_le_mul_left 45 hpe) hrf
    exact hfuel.trans (Nat.mul_le_mul_right _ h1)
  have hok : 45 * p^e * r^f < capB → bootGen minM mult capB 8 (r + 2) (45 * p^e * r^f) (78 * powerSum p e * powerSum r f) = true := by
    intro hlt
    have hlt_p : 45 * p^e < capB := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
    have hp_ok := powers_sound (by omega) he (by decide) hcap_le hlt_p hboot
    exact powers_sound (by omega) hf (by positivity) hcap_le hlt hp_ok
  obtain ⟨u, hu, hcov_n⟩ := scale_tail_gen hgb hnr hvlo hmult hcap hcap_le hminM_le hsc0 hmp hpref (by omega) fit lu hfuel_m hok hnlt hab hprim
  let z := 78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)
  by_cases hz : z ∈ gaps
  · obtain _ | ⟨⟨t, et⟩, ys'⟩ := ys
    · exact absurd rfl hne
    have hw_top := hwalk z hz h2E h3E
    have hlt_pr : 45 * p^e * r^f < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (tail_pos fit)).trans_lt hnlt
    have hlt_p : 45 * p^e < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt_pr
    have hw_p := powers_sound (by omega) he (by decide) (by decide) hlt_p hw_top
    have hw := powers_sound (by omega) hf (by positivity) (by decide) hlt_pr hw_p
    have hz_pos : 0 < z := by dsimp only [z]; omega
    have hs_gt : z < 78 * powerSum p e * powerSum r f := by
      have hzg : z ≤ g := hgb z hz
      have hp_s : p + 1 ≤ powerSum p e := by
        have : powerSum p 1 ≤ powerSum p e := by
          have go : ∀ a, 1 ≤ a → powerSum p 1 ≤ powerSum p a := by
            intro a ha; induction a with
            | zero => omega
            | succ a ih =>
              rcases eq_or_lt_of_le ha with heq | hlt'
              · rw [← heq]
              · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
          exact go e he
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using this
      have hr_s : r + 1 ≤ powerSum r f := by
        have : powerSum r 1 ≤ powerSum r f := by
          have go : ∀ a, 1 ≤ a → powerSum r 1 ≤ powerSum r a := by
            intro a ha; induction a with
            | zero => omega
            | succ a ih =>
              rcases eq_or_lt_of_le ha with heq | hlt'
              · rw [← heq]
              · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
          exact go f hf
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using this
      have h2m_g : g < 45 * p * r := by
        have h1 : 3 * (g + 9) ≤ 90 * r := Nat.le_of_mul_le_mul_right (by linarith [hsafep]) hp.pos
        have h2 : 30 * r ≤ 45 * p * r := Nat.mul_le_mul_right r (by omega)
        omega
      have : 45 * p * r ≤ 78 * (p + 1) * (r + 1) :=
        Nat.mul_le_mul (by omega : 45 * p ≤ 78 * (p + 1)) (by omega : r ≤ r + 1)
      have : 78 * (p + 1) * (r + 1) ≤ 78 * powerSum p e * powerSum r f :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 78 hp_s) hr_s
      omega
    have heq : 78 * powerSum p e * powerSum r f * divisorSum ((t, et) :: ys') =
        2 * (45 * p^e * r^f * number ((t, et) :: ys')) + z := by dsimp only [z]; omega
    exact False.elim (walk_sound hw hmin (by omega) hmp hs_gt hz_pos fit rep lu lu hnlt heq)
  · exact hcov_n z (by dsimp only [z]; omega) hz

private theorem case_p17_r19 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (19 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 19^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 19^f * number ys) < 78 * powerSum 17 e * powerSum 19 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 19^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 19 f * divisorSum ys - 2 * (45 * 17^e * 19^f * number ys)) ≤ 45 * 17^e * 19^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 19 f * divisorSum ys - 2 * (45 * 17^e * 19^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 19 f * divisorSum ys - 2 * (45 * 17^e * 19^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 19^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 19 f * divisorSum ys - 2 * (45 * 17^e * 19^f * number ys) :=
  solve_H1_pair (p := 17) (r := 19) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r19)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 14535) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 38) (n_cov := 13533) (last := 17) (L := [1, 3, 5, 9, 15, 17]) (D := [19, 45, 51, 57, 85, 95, 153, 171, 255, 285, 323, 765, 855, 969, 1615, 2907, 4845])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r19_pl.down norun_p17_r19_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r19 (fun z hz h2 h3 => by simp only [gaps_p17_r19, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r23 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (23 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 23^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 23^f * number ys) < 78 * powerSum 17 e * powerSum 23 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 23^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 23 f * divisorSum ys - 2 * (45 * 17^e * 23^f * number ys)) ≤ 45 * 17^e * 23^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 23 f * divisorSum ys - 2 * (45 * 17^e * 23^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 23 f * divisorSum ys - 2 * (45 * 17^e * 23^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 23^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 23 f * divisorSum ys - 2 * (45 * 17^e * 23^f * number ys) :=
  solve_H1_pair (p := 17) (r := 23) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r23)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 17595) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 38) (n_cov := 16089) (last := 17) (L := [1, 3, 5, 9, 15, 17]) (D := [23, 45, 51, 69, 85, 115, 153, 207, 255, 345, 391, 765, 1035, 1173, 1955, 3519, 5865])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r23_pl.down norun_p17_r23_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r23 (fun z hz h2 h3 => by simp only [gaps_p17_r23, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r29 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (29 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 29^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 29^f * number ys) < 78 * powerSum 17 e * powerSum 29 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 29^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 29 f * divisorSum ys - 2 * (45 * 17^e * 29^f * number ys)) ≤ 45 * 17^e * 29^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 29 f * divisorSum ys - 2 * (45 * 17^e * 29^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 29 f * divisorSum ys - 2 * (45 * 17^e * 29^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 29^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 29 f * divisorSum ys - 2 * (45 * 17^e * 29^f * number ys) :=
  solve_H1_pair (p := 17) (r := 29) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r29)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 22185) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 67) (n_cov := 19923) (last := 29) (L := [1, 3, 5, 9, 15, 17, 29]) (D := [45, 51, 85, 87, 145, 153, 255, 261, 435, 493, 765, 1305, 1479, 2465, 4437, 7395])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r29_pl.down norun_p17_r29_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r29 (fun z hz h2 h3 => by simp only [gaps_p17_r29, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r31 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (31 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 31^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 31^f * number ys) < 78 * powerSum 17 e * powerSum 31 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 31^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 31 f * divisorSum ys - 2 * (45 * 17^e * 31^f * number ys)) ≤ 45 * 17^e * 31^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 31 f * divisorSum ys - 2 * (45 * 17^e * 31^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 31 f * divisorSum ys - 2 * (45 * 17^e * 31^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 31^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 31 f * divisorSum ys - 2 * (45 * 17^e * 31^f * number ys) :=
  solve_H1_pair (p := 17) (r := 31) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r31)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 23715) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 69) (n_cov := 21201) (last := 31) (L := [1, 3, 5, 9, 15, 17, 31]) (D := [45, 51, 85, 93, 153, 155, 255, 279, 465, 527, 765, 1395, 1581, 2635, 4743, 7905])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r31_pl.down norun_p17_r31_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r31 (fun z hz h2 h3 => by simp only [gaps_p17_r31, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r37 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (37 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 37^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 37^f * number ys) < 78 * powerSum 17 e * powerSum 37 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 37^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 37 f * divisorSum ys - 2 * (45 * 17^e * 37^f * number ys)) ≤ 45 * 17^e * 37^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 37 f * divisorSum ys - 2 * (45 * 17^e * 37^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 37 f * divisorSum ys - 2 * (45 * 17^e * 37^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 37^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 37 f * divisorSum ys - 2 * (45 * 17^e * 37^f * number ys) :=
  solve_H1_pair (p := 17) (r := 37) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r37)
    (g := 39) (v_lo := 2) (r_len := 1) (minM := 28305) (mult := 6) (capB := 78000000000)
    (mr := 2) (k := 92) (n_cov := 25007) (last := 45) (L := [1, 3, 5, 9, 15, 17, 37, 45]) (D := [51, 85, 111, 153, 185, 255, 333, 555, 629, 765, 1665, 1887, 3145, 5661, 9435])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r37_pl.down norun_p17_r37_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r37 (fun z hz h2 h3 => by simp only [gaps_p17_r37, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r41 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 41^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 41^f * number ys) < 78 * powerSum 17 e * powerSum 41 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 41^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 41 f * divisorSum ys - 2 * (45 * 17^e * 41^f * number ys)) ≤ 45 * 17^e * 41^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 41 f * divisorSum ys - 2 * (45 * 17^e * 41^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 41 f * divisorSum ys - 2 * (45 * 17^e * 41^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 41^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 41 f * divisorSum ys - 2 * (45 * 17^e * 41^f * number ys) :=
  solve_H1_pair (p := 17) (r := 41) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r41)
    (g := 43) (v_lo := 2) (r_len := 1) (minM := 31365) (mult := 6) (capB := 78000000000)
    (mr := 2) (k := 143) (n_cov := 27559) (last := 51) (L := [1, 3, 5, 9, 15, 17, 41, 45, 51]) (D := [85, 123, 153, 205, 255, 369, 615, 697, 765, 1845, 2091, 3485, 6273, 10455])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r41_pl.down norun_p17_r41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r41 (fun z hz h2 h3 => by simp only [gaps_p17_r41, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 43^f * number ys) < 78 * powerSum 17 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 43 f * divisorSum ys - 2 * (45 * 17^e * 43^f * number ys)) ≤ 45 * 17^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 43 f * divisorSum ys - 2 * (45 * 17^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 43 f * divisorSum ys - 2 * (45 * 17^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 43 f * divisorSum ys - 2 * (45 * 17^e * 43^f * number ys) :=
  solve_H1_pair (p := 17) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r43)
    (g := 39) (v_lo := 1) (r_len := 1) (minM := 32895) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 98) (n_cov := 28841) (last := 45) (L := [1, 3, 5, 9, 15, 17, 43, 45]) (D := [51, 85, 129, 153, 215, 255, 387, 645, 731, 765, 1935, 2193, 3655, 6579, 10965])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r43_pl.down norun_p17_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r43 (fun z hz h2 h3 => by simp only [gaps_p17_r43, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 47^f * number ys) < 78 * powerSum 17 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 47 f * divisorSum ys - 2 * (45 * 17^e * 47^f * number ys)) ≤ 45 * 17^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 47 f * divisorSum ys - 2 * (45 * 17^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 47 f * divisorSum ys - 2 * (45 * 17^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 47 f * divisorSum ys - 2 * (45 * 17^e * 47^f * number ys) :=
  solve_H1_pair (p := 17) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r47)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 35955) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 98) (n_cov := 31393) (last := 47) (L := [1, 3, 5, 9, 15, 17, 45, 47]) (D := [51, 85, 141, 153, 235, 255, 423, 705, 765, 799, 2115, 2397, 3995, 7191, 11985])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r47_pl.down norun_p17_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r47 (fun z hz h2 h3 => by simp only [gaps_p17_r47, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 53^f * number ys) < 78 * powerSum 17 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 53 f * divisorSum ys - 2 * (45 * 17^e * 53^f * number ys)) ≤ 45 * 17^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 53 f * divisorSum ys - 2 * (45 * 17^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 53 f * divisorSum ys - 2 * (45 * 17^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 53 f * divisorSum ys - 2 * (45 * 17^e * 53^f * number ys) :=
  solve_H1_pair (p := 17) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r53)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 40545) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 102) (n_cov := 35227) (last := 51) (L := [1, 3, 5, 9, 15, 17, 45, 51]) (D := [53, 85, 153, 159, 255, 265, 477, 765, 795, 901, 2385, 2703, 4505, 8109, 13515])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r53_pl.down norun_p17_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r53 (fun z hz h2 h3 => by simp only [gaps_p17_r53, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 59^f * number ys) < 78 * powerSum 17 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 59 f * divisorSum ys - 2 * (45 * 17^e * 59^f * number ys)) ≤ 45 * 17^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 59 f * divisorSum ys - 2 * (45 * 17^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 59 f * divisorSum ys - 2 * (45 * 17^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 59 f * divisorSum ys - 2 * (45 * 17^e * 59^f * number ys) :=
  solve_H1_pair (p := 17) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r59)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 45135) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 102) (n_cov := 39061) (last := 51) (L := [1, 3, 5, 9, 15, 17, 45, 51]) (D := [59, 85, 153, 177, 255, 295, 531, 765, 885, 1003, 2655, 3009, 5015, 9027, 15045])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r59_pl.down norun_p17_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r59 (fun z hz h2 h3 => by simp only [gaps_p17_r59, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 61^f * number ys) < 78 * powerSum 17 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 61 f * divisorSum ys - 2 * (45 * 17^e * 61^f * number ys)) ≤ 45 * 17^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 61 f * divisorSum ys - 2 * (45 * 17^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 61 f * divisorSum ys - 2 * (45 * 17^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 61 f * divisorSum ys - 2 * (45 * 17^e * 61^f * number ys) :=
  solve_H1_pair (p := 17) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r61)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 46665) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 163) (n_cov := 40339) (last := 61) (L := [1, 3, 5, 9, 15, 17, 45, 51, 61]) (D := [85, 153, 183, 255, 305, 549, 765, 915, 1037, 2745, 3111, 5185, 9333, 15555])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r61_pl.down norun_p17_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r61 (fun z hz h2 h3 => by simp only [gaps_p17_r61, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 67^f * number ys) < 78 * powerSum 17 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 67 f * divisorSum ys - 2 * (45 * 17^e * 67^f * number ys)) ≤ 45 * 17^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 67 f * divisorSum ys - 2 * (45 * 17^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 67 f * divisorSum ys - 2 * (45 * 17^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 67 f * divisorSum ys - 2 * (45 * 17^e * 67^f * number ys) :=
  solve_H1_pair (p := 17) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r67)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 51255) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 169) (n_cov := 44173) (last := 67) (L := [1, 3, 5, 9, 15, 17, 45, 51, 67]) (D := [85, 153, 201, 255, 335, 603, 765, 1005, 1139, 3015, 3417, 5695, 10251, 17085])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r67_pl.down norun_p17_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r67 (fun z hz h2 h3 => by simp only [gaps_p17_r67, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 71^f * number ys) < 78 * powerSum 17 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 71 f * divisorSum ys - 2 * (45 * 17^e * 71^f * number ys)) ≤ 45 * 17^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 71 f * divisorSum ys - 2 * (45 * 17^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 71 f * divisorSum ys - 2 * (45 * 17^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 71 f * divisorSum ys - 2 * (45 * 17^e * 71^f * number ys) :=
  solve_H1_pair (p := 17) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r71)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 54315) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 173) (n_cov := 46729) (last := 71) (L := [1, 3, 5, 9, 15, 17, 45, 51, 71]) (D := [85, 153, 213, 255, 355, 639, 765, 1065, 1207, 3195, 3621, 6035, 10863, 18105])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r71_pl.down norun_p17_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r71 (fun z hz h2 h3 => by simp only [gaps_p17_r71, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 73^f * number ys) < 78 * powerSum 17 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 73 f * divisorSum ys - 2 * (45 * 17^e * 73^f * number ys)) ≤ 45 * 17^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 73 f * divisorSum ys - 2 * (45 * 17^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 73 f * divisorSum ys - 2 * (45 * 17^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 73 f * divisorSum ys - 2 * (45 * 17^e * 73^f * number ys) :=
  solve_H1_pair (p := 17) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r73)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 55845) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 175) (n_cov := 48007) (last := 73) (L := [1, 3, 5, 9, 15, 17, 45, 51, 73]) (D := [85, 153, 219, 255, 365, 657, 765, 1095, 1241, 3285, 3723, 6205, 11169, 18615])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r73_pl.down norun_p17_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r73 (fun z hz h2 h3 => by simp only [gaps_p17_r73, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 79^f * number ys) < 78 * powerSum 17 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 79 f * divisorSum ys - 2 * (45 * 17^e * 79^f * number ys)) ≤ 45 * 17^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 79 f * divisorSum ys - 2 * (45 * 17^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 79 f * divisorSum ys - 2 * (45 * 17^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 79 f * divisorSum ys - 2 * (45 * 17^e * 79^f * number ys) :=
  solve_H1_pair (p := 17) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r79)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 60435) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 181) (n_cov := 51841) (last := 79) (L := [1, 3, 5, 9, 15, 17, 45, 51, 79]) (D := [85, 153, 237, 255, 395, 711, 765, 1185, 1343, 3555, 4029, 6715, 12087, 20145])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r79_pl.down norun_p17_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r79 (fun z hz h2 h3 => by simp only [gaps_p17_r79, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r83 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 83^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 83^f * number ys) < 78 * powerSum 17 e * powerSum 83 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 83^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 83 f * divisorSum ys - 2 * (45 * 17^e * 83^f * number ys)) ≤ 45 * 17^e * 83^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 83 f * divisorSum ys - 2 * (45 * 17^e * 83^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 83 f * divisorSum ys - 2 * (45 * 17^e * 83^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 83^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 83 f * divisorSum ys - 2 * (45 * 17^e * 83^f * number ys) :=
  solve_H1_pair (p := 17) (r := 83) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r83)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 63495) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 185) (n_cov := 54397) (last := 83) (L := [1, 3, 5, 9, 15, 17, 45, 51, 83]) (D := [85, 153, 249, 255, 415, 747, 765, 1245, 1411, 3735, 4233, 7055, 12699, 21165])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r83_pl.down norun_p17_r83_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r83 (fun z hz h2 h3 => by simp only [gaps_p17_r83, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r89 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 89^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 89^f * number ys) < 78 * powerSum 17 e * powerSum 89 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 89^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 89 f * divisorSum ys - 2 * (45 * 17^e * 89^f * number ys)) ≤ 45 * 17^e * 89^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 89 f * divisorSum ys - 2 * (45 * 17^e * 89^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 89 f * divisorSum ys - 2 * (45 * 17^e * 89^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 89^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 89 f * divisorSum ys - 2 * (45 * 17^e * 89^f * number ys) :=
  solve_H1_pair (p := 17) (r := 89) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r89)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 68085) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 187) (n_cov := 58231) (last := 85) (L := [1, 3, 5, 9, 15, 17, 45, 51, 85]) (D := [89, 153, 255, 267, 445, 765, 801, 1335, 1513, 4005, 4539, 7565, 13617, 22695])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r89_pl.down norun_p17_r89_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r89 (fun z hz h2 h3 => by simp only [gaps_p17_r89, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r97 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (97 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 97^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 97^f * number ys) < 78 * powerSum 17 e * powerSum 97 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 97^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 97 f * divisorSum ys - 2 * (45 * 17^e * 97^f * number ys)) ≤ 45 * 17^e * 97^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 97 f * divisorSum ys - 2 * (45 * 17^e * 97^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 97 f * divisorSum ys - 2 * (45 * 17^e * 97^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 97^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 97 f * divisorSum ys - 2 * (45 * 17^e * 97^f * number ys) :=
  solve_H1_pair (p := 17) (r := 97) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r97)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 74205) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 187) (n_cov := 63343) (last := 85) (L := [1, 3, 5, 9, 15, 17, 45, 51, 85]) (D := [97, 153, 255, 291, 485, 765, 873, 1455, 1649, 4365, 4947, 8245, 14841, 24735])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r97_pl.down norun_p17_r97_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r97 (fun z hz h2 h3 => by simp only [gaps_p17_r97, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r101 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (101 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 101^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 101^f * number ys) < 78 * powerSum 17 e * powerSum 101 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 101^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 101 f * divisorSum ys - 2 * (45 * 17^e * 101^f * number ys)) ≤ 45 * 17^e * 101^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 101 f * divisorSum ys - 2 * (45 * 17^e * 101^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 101 f * divisorSum ys - 2 * (45 * 17^e * 101^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 101^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 101 f * divisorSum ys - 2 * (45 * 17^e * 101^f * number ys) :=
  solve_H1_pair (p := 17) (r := 101) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r101)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 77265) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 187) (n_cov := 65899) (last := 85) (L := [1, 3, 5, 9, 15, 17, 45, 51, 85]) (D := [101, 153, 255, 303, 505, 765, 909, 1515, 1717, 4545, 5151, 8585, 15453, 25755])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r101_pl.down norun_p17_r101_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r101 (fun z hz h2 h3 => by simp only [gaps_p17_r101, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p17_r103 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (103 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * 103^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * 103^f * number ys) < 78 * powerSum 17 e * powerSum 103 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * 103^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum 103 f * divisorSum ys - 2 * (45 * 17^e * 103^f * number ys)) ≤ 45 * 17^e * 103^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum 103 f * divisorSum ys - 2 * (45 * 17^e * 103^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum 103 f * divisorSum ys - 2 * (45 * 17^e * 103^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * 103^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum 103 f * divisorSum ys - 2 * (45 * 17^e * 103^f * number ys) :=
  solve_H1_pair (p := 17) (r := 103) (e := e) (f := f) (ys := ys) (gaps := gaps_p17_r103)
    (g := 43) (v_lo := 1) (r_len := 1) (minM := 78795) (mult := 5) (capB := 71000000000)
    (mr := 2) (k := 187) (n_cov := 67177) (last := 85) (L := [1, 3, 5, 9, 15, 17, 45, 51, 85]) (D := [103, 153, 255, 309, 515, 765, 927, 1545, 1751, 4635, 5253, 8755, 15759, 26265])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p17_r103_pl.down norun_p17_r103_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17_r103 (fun z hz h2 h3 => by simp only [gaps_p17_r103, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem prime_p17 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 17 < r) (hr_lt : r < 104)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 17^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 17^e * r^f * number ys) < 78 * powerSum 17 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 17^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 17 e * powerSum r f * divisorSum ys - 2 * (45 * 17^e * r^f * number ys)) ≤ 45 * 17^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 17 e * powerSum r f * divisorSum ys - 2 * (45 * 17^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 17 e * powerSum r f * divisorSum ys - 2 * (45 * 17^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 17^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 17 e * powerSum r f * divisorSum ys - 2 * (45 * 17^e * r^f * number ys) := by
  have hr_mem : r ∈ ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] : List ℕ) := by
    have hchk : ∀ x < 104, 17 < x → x.Prime → x ∈ ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p17_r19 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p17_r23 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p17_r29 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p17_r31 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p17_r37 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p17_r41 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p17_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p17_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_7 with rfl | hr_m_8
  · exact case_p17_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_8 with rfl | hr_m_9
  · exact case_p17_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_9 with rfl | hr_m_10
  · exact case_p17_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_10 with rfl | hr_m_11
  · exact case_p17_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_11 with rfl | hr_m_12
  · exact case_p17_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_12 with rfl | hr_m_13
  · exact case_p17_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_13 with rfl | hr_m_14
  · exact case_p17_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_14 with rfl | hr_m_15
  · exact case_p17_r83 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_15 with rfl | hr_m_16
  · exact case_p17_r89 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_16 with rfl | hr_m_17
  · exact case_p17_r97 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_17 with rfl | hr_m_18
  · exact case_p17_r101 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_18; exact case_p17_r103 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p19_r23 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (23 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 23^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 23^f * number ys) < 78 * powerSum 19 e * powerSum 23 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 23^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 23 f * divisorSum ys - 2 * (45 * 19^e * 23^f * number ys)) ≤ 45 * 19^e * 23^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 23 f * divisorSum ys - 2 * (45 * 19^e * 23^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 23 f * divisorSum ys - 2 * (45 * 19^e * 23^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 23^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 23 f * divisorSum ys - 2 * (45 * 19^e * 23^f * number ys) :=
  solve_H1_pair (p := 19) (r := 23) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r23)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 19665) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 63) (n_cov := 17763) (last := 23) (L := [1, 3, 5, 9, 15, 19, 23]) (D := [45, 57, 69, 95, 115, 171, 207, 285, 345, 437, 855, 1035, 1311, 2185, 3933, 6555])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r23_pl.down norun_p19_r23_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r23 (fun z hz h2 h3 => by simp only [gaps_p19_r23, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r29 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (29 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 29^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 29^f * number ys) < 78 * powerSum 19 e * powerSum 29 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 29^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 29 f * divisorSum ys - 2 * (45 * 19^e * 29^f * number ys)) ≤ 45 * 19^e * 29^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 29 f * divisorSum ys - 2 * (45 * 19^e * 29^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 29 f * divisorSum ys - 2 * (45 * 19^e * 29^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 29^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 29 f * divisorSum ys - 2 * (45 * 19^e * 29^f * number ys) :=
  solve_H1_pair (p := 19) (r := 29) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r29)
    (g := 26) (v_lo := 1) (r_len := 1) (minM := 24795) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 99) (n_cov := 21978) (last := 45) (L := [1, 3, 5, 9, 15, 19, 29, 45]) (D := [57, 87, 95, 145, 171, 261, 285, 435, 551, 855, 1305, 1653, 2755, 4959, 8265])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r29_pl.down norun_p19_r29_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r29 (fun z hz h2 h3 => by simp only [gaps_p19_r29, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r31 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (31 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 31^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 31^f * number ys) < 78 * powerSum 19 e * powerSum 31 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 31^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 31 f * divisorSum ys - 2 * (45 * 19^e * 31^f * number ys)) ≤ 45 * 19^e * 31^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 31 f * divisorSum ys - 2 * (45 * 19^e * 31^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 31 f * divisorSum ys - 2 * (45 * 19^e * 31^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 31^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 31 f * divisorSum ys - 2 * (45 * 19^e * 31^f * number ys) :=
  solve_H1_pair (p := 19) (r := 31) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r31)
    (g := 26) (v_lo := 1) (r_len := 1) (minM := 26505) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 101) (n_cov := 23388) (last := 45) (L := [1, 3, 5, 9, 15, 19, 31, 45]) (D := [57, 93, 95, 155, 171, 279, 285, 465, 589, 855, 1395, 1767, 2945, 5301, 8835])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r31_pl.down norun_p19_r31_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r31 (fun z hz h2 h3 => by simp only [gaps_p19_r31, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r37 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (37 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 37^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 37^f * number ys) < 78 * powerSum 19 e * powerSum 37 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 37^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 37 f * divisorSum ys - 2 * (45 * 19^e * 37^f * number ys)) ≤ 45 * 19^e * 37^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 37 f * divisorSum ys - 2 * (45 * 19^e * 37^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 37 f * divisorSum ys - 2 * (45 * 19^e * 37^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 37^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 37 f * divisorSum ys - 2 * (45 * 19^e * 37^f * number ys) :=
  solve_H1_pair (p := 19) (r := 37) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r37)
    (g := 26) (v_lo := 1) (r_len := 1) (minM := 31635) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 107) (n_cov := 27618) (last := 45) (L := [1, 3, 5, 9, 15, 19, 37, 45]) (D := [57, 95, 111, 171, 185, 285, 333, 555, 703, 855, 1665, 2109, 3515, 6327, 10545])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r37_pl.down norun_p19_r37_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r37 (fun z hz h2 h3 => by simp only [gaps_p19_r37, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r41 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 41^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 41^f * number ys) < 78 * powerSum 19 e * powerSum 41 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 41^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 41 f * divisorSum ys - 2 * (45 * 19^e * 41^f * number ys)) ≤ 45 * 19^e * 41^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 41 f * divisorSum ys - 2 * (45 * 19^e * 41^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 41 f * divisorSum ys - 2 * (45 * 19^e * 41^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 41^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 41 f * divisorSum ys - 2 * (45 * 19^e * 41^f * number ys) :=
  solve_H1_pair (p := 19) (r := 41) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r41)
    (g := 26) (v_lo := 1) (r_len := 1) (minM := 35055) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 111) (n_cov := 30438) (last := 45) (L := [1, 3, 5, 9, 15, 19, 41, 45]) (D := [57, 95, 123, 171, 205, 285, 369, 615, 779, 855, 1845, 2337, 3895, 7011, 11685])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r41_pl.down norun_p19_r41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r41 (fun z hz h2 h3 => by simp only [gaps_p19_r41, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 43^f * number ys) < 78 * powerSum 19 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 43 f * divisorSum ys - 2 * (45 * 19^e * 43^f * number ys)) ≤ 45 * 19^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 43 f * divisorSum ys - 2 * (45 * 19^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 43 f * divisorSum ys - 2 * (45 * 19^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 43 f * divisorSum ys - 2 * (45 * 19^e * 43^f * number ys) :=
  solve_H1_pair (p := 19) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r43)
    (g := 41) (v_lo := 1) (r_len := 1) (minM := 36765) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 98) (n_cov := 31833) (last := 45) (L := [1, 3, 5, 9, 15, 19, 43, 45]) (D := [57, 95, 129, 171, 215, 285, 387, 645, 817, 855, 1935, 2451, 4085, 7353, 12255])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r43_pl.down norun_p19_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r43 (fun z hz h2 h3 => by simp only [gaps_p19_r43, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 47^f * number ys) < 78 * powerSum 19 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 47 f * divisorSum ys - 2 * (45 * 19^e * 47^f * number ys)) ≤ 45 * 19^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 47 f * divisorSum ys - 2 * (45 * 19^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 47 f * divisorSum ys - 2 * (45 * 19^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 47 f * divisorSum ys - 2 * (45 * 19^e * 47^f * number ys) :=
  solve_H1_pair (p := 19) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r47)
    (g := 41) (v_lo := 1) (r_len := 1) (minM := 40185) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 102) (n_cov := 34653) (last := 47) (L := [1, 3, 5, 9, 15, 19, 45, 47]) (D := [57, 95, 141, 171, 235, 285, 423, 705, 855, 893, 2115, 2679, 4465, 8037, 13395])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r47_pl.down norun_p19_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r47 (fun z hz h2 h3 => by simp only [gaps_p19_r47, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 53^f * number ys) < 78 * powerSum 19 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 53 f * divisorSum ys - 2 * (45 * 19^e * 53^f * number ys)) ≤ 45 * 19^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 53 f * divisorSum ys - 2 * (45 * 19^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 53 f * divisorSum ys - 2 * (45 * 19^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 53 f * divisorSum ys - 2 * (45 * 19^e * 53^f * number ys) :=
  solve_H1_pair (p := 19) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r53)
    (g := 41) (v_lo := 1) (r_len := 1) (minM := 45315) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 108) (n_cov := 38883) (last := 53) (L := [1, 3, 5, 9, 15, 19, 45, 53]) (D := [57, 95, 159, 171, 265, 285, 477, 795, 855, 1007, 2385, 3021, 5035, 9063, 15105])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r53_pl.down norun_p19_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r53 (fun z hz h2 h3 => by simp only [gaps_p19_r53, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 59^f * number ys) < 78 * powerSum 19 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 59 f * divisorSum ys - 2 * (45 * 19^e * 59^f * number ys)) ≤ 45 * 19^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 59 f * divisorSum ys - 2 * (45 * 19^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 59 f * divisorSum ys - 2 * (45 * 19^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 59 f * divisorSum ys - 2 * (45 * 19^e * 59^f * number ys) :=
  solve_H1_pair (p := 19) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r59)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 50445) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 156) (n_cov := 43098) (last := 59) (L := [1, 3, 5, 9, 15, 19, 45, 57, 59]) (D := [95, 171, 177, 285, 295, 531, 855, 885, 1121, 2655, 3363, 5605, 10089, 16815])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r59_pl.down norun_p19_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r59 (fun z hz h2 h3 => by simp only [gaps_p19_r59, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 61^f * number ys) < 78 * powerSum 19 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 61 f * divisorSum ys - 2 * (45 * 19^e * 61^f * number ys)) ≤ 45 * 19^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 61 f * divisorSum ys - 2 * (45 * 19^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 61 f * divisorSum ys - 2 * (45 * 19^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 61 f * divisorSum ys - 2 * (45 * 19^e * 61^f * number ys) :=
  solve_H1_pair (p := 19) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r61)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 52155) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 158) (n_cov := 44508) (last := 61) (L := [1, 3, 5, 9, 15, 19, 45, 57, 61]) (D := [95, 171, 183, 285, 305, 549, 855, 915, 1159, 2745, 3477, 5795, 10431, 17385])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r61_pl.down norun_p19_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r61 (fun z hz h2 h3 => by simp only [gaps_p19_r61, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 67^f * number ys) < 78 * powerSum 19 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 67 f * divisorSum ys - 2 * (45 * 19^e * 67^f * number ys)) ≤ 45 * 19^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 67 f * divisorSum ys - 2 * (45 * 19^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 67 f * divisorSum ys - 2 * (45 * 19^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 67 f * divisorSum ys - 2 * (45 * 19^e * 67^f * number ys) :=
  solve_H1_pair (p := 19) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r67)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 57285) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 164) (n_cov := 48738) (last := 67) (L := [1, 3, 5, 9, 15, 19, 45, 57, 67]) (D := [95, 171, 201, 285, 335, 603, 855, 1005, 1273, 3015, 3819, 6365, 11457, 19095])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r67_pl.down norun_p19_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r67 (fun z hz h2 h3 => by simp only [gaps_p19_r67, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 71^f * number ys) < 78 * powerSum 19 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 71 f * divisorSum ys - 2 * (45 * 19^e * 71^f * number ys)) ≤ 45 * 19^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 71 f * divisorSum ys - 2 * (45 * 19^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 71 f * divisorSum ys - 2 * (45 * 19^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 71 f * divisorSum ys - 2 * (45 * 19^e * 71^f * number ys) :=
  solve_H1_pair (p := 19) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r71)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 60705) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 168) (n_cov := 51558) (last := 71) (L := [1, 3, 5, 9, 15, 19, 45, 57, 71]) (D := [95, 171, 213, 285, 355, 639, 855, 1065, 1349, 3195, 4047, 6745, 12141, 20235])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r71_pl.down norun_p19_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r71 (fun z hz h2 h3 => by simp only [gaps_p19_r71, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 73^f * number ys) < 78 * powerSum 19 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 73 f * divisorSum ys - 2 * (45 * 19^e * 73^f * number ys)) ≤ 45 * 19^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 73 f * divisorSum ys - 2 * (45 * 19^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 73 f * divisorSum ys - 2 * (45 * 19^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 73 f * divisorSum ys - 2 * (45 * 19^e * 73^f * number ys) :=
  solve_H1_pair (p := 19) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r73)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 62415) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 170) (n_cov := 52968) (last := 73) (L := [1, 3, 5, 9, 15, 19, 45, 57, 73]) (D := [95, 171, 219, 285, 365, 657, 855, 1095, 1387, 3285, 4161, 6935, 12483, 20805])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r73_pl.down norun_p19_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r73 (fun z hz h2 h3 => by simp only [gaps_p19_r73, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 79^f * number ys) < 78 * powerSum 19 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 79 f * divisorSum ys - 2 * (45 * 19^e * 79^f * number ys)) ≤ 45 * 19^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 79 f * divisorSum ys - 2 * (45 * 19^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 79 f * divisorSum ys - 2 * (45 * 19^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 79 f * divisorSum ys - 2 * (45 * 19^e * 79^f * number ys) :=
  solve_H1_pair (p := 19) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r79)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 67545) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 176) (n_cov := 57198) (last := 79) (L := [1, 3, 5, 9, 15, 19, 45, 57, 79]) (D := [95, 171, 237, 285, 395, 711, 855, 1185, 1501, 3555, 4503, 7505, 13509, 22515])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r79_pl.down norun_p19_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r79 (fun z hz h2 h3 => by simp only [gaps_p19_r79, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r83 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 83^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 83^f * number ys) < 78 * powerSum 19 e * powerSum 83 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 83^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 83 f * divisorSum ys - 2 * (45 * 19^e * 83^f * number ys)) ≤ 45 * 19^e * 83^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 83 f * divisorSum ys - 2 * (45 * 19^e * 83^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 83 f * divisorSum ys - 2 * (45 * 19^e * 83^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 83^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 83 f * divisorSum ys - 2 * (45 * 19^e * 83^f * number ys) :=
  solve_H1_pair (p := 19) (r := 83) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r83)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 70965) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 180) (n_cov := 60018) (last := 83) (L := [1, 3, 5, 9, 15, 19, 45, 57, 83]) (D := [95, 171, 249, 285, 415, 747, 855, 1245, 1577, 3735, 4731, 7885, 14193, 23655])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r83_pl.down norun_p19_r83_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r83 (fun z hz h2 h3 => by simp only [gaps_p19_r83, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r89 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 89^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 89^f * number ys) < 78 * powerSum 19 e * powerSum 89 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 89^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 89 f * divisorSum ys - 2 * (45 * 19^e * 89^f * number ys)) ≤ 45 * 19^e * 89^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 89 f * divisorSum ys - 2 * (45 * 19^e * 89^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 89 f * divisorSum ys - 2 * (45 * 19^e * 89^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 89^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 89 f * divisorSum ys - 2 * (45 * 19^e * 89^f * number ys) :=
  solve_H1_pair (p := 19) (r := 89) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r89)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 76095) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 186) (n_cov := 64248) (last := 89) (L := [1, 3, 5, 9, 15, 19, 45, 57, 89]) (D := [95, 171, 267, 285, 445, 801, 855, 1335, 1691, 4005, 5073, 8455, 15219, 25365])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r89_pl.down norun_p19_r89_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r89 (fun z hz h2 h3 => by simp only [gaps_p19_r89, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r97 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (97 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 97^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 97^f * number ys) < 78 * powerSum 19 e * powerSum 97 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 97^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 97 f * divisorSum ys - 2 * (45 * 19^e * 97^f * number ys)) ≤ 45 * 19^e * 97^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 97 f * divisorSum ys - 2 * (45 * 19^e * 97^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 97 f * divisorSum ys - 2 * (45 * 19^e * 97^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 97^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 97 f * divisorSum ys - 2 * (45 * 19^e * 97^f * number ys) :=
  solve_H1_pair (p := 19) (r := 97) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r97)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 82935) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 192) (n_cov := 69888) (last := 95) (L := [1, 3, 5, 9, 15, 19, 45, 57, 95]) (D := [97, 171, 285, 291, 485, 855, 873, 1455, 1843, 4365, 5529, 9215, 16587, 27645])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r97_pl.down norun_p19_r97_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r97 (fun z hz h2 h3 => by simp only [gaps_p19_r97, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r101 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (101 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 101^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 101^f * number ys) < 78 * powerSum 19 e * powerSum 101 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 101^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 101 f * divisorSum ys - 2 * (45 * 19^e * 101^f * number ys)) ≤ 45 * 19^e * 101^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 101 f * divisorSum ys - 2 * (45 * 19^e * 101^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 101 f * divisorSum ys - 2 * (45 * 19^e * 101^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 101^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 101 f * divisorSum ys - 2 * (45 * 19^e * 101^f * number ys) :=
  solve_H1_pair (p := 19) (r := 101) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r101)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 86355) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 192) (n_cov := 72708) (last := 95) (L := [1, 3, 5, 9, 15, 19, 45, 57, 95]) (D := [101, 171, 285, 303, 505, 855, 909, 1515, 1919, 4545, 5757, 9595, 17271, 28785])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r101_pl.down norun_p19_r101_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r101 (fun z hz h2 h3 => by simp only [gaps_p19_r101, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r103 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (103 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 103^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 103^f * number ys) < 78 * powerSum 19 e * powerSum 103 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 103^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 103 f * divisorSum ys - 2 * (45 * 19^e * 103^f * number ys)) ≤ 45 * 19^e * 103^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 103 f * divisorSum ys - 2 * (45 * 19^e * 103^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 103 f * divisorSum ys - 2 * (45 * 19^e * 103^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 103^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 103 f * divisorSum ys - 2 * (45 * 19^e * 103^f * number ys) :=
  solve_H1_pair (p := 19) (r := 103) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r103)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 88065) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 192) (n_cov := 74118) (last := 95) (L := [1, 3, 5, 9, 15, 19, 45, 57, 95]) (D := [103, 171, 285, 309, 515, 855, 927, 1545, 1957, 4635, 5871, 9785, 17613, 29355])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r103_pl.down norun_p19_r103_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r103 (fun z hz h2 h3 => by simp only [gaps_p19_r103, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p19_r107 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (107 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * 107^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * 107^f * number ys) < 78 * powerSum 19 e * powerSum 107 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * 107^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum 107 f * divisorSum ys - 2 * (45 * 19^e * 107^f * number ys)) ≤ 45 * 19^e * 107^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum 107 f * divisorSum ys - 2 * (45 * 19^e * 107^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum 107 f * divisorSum ys - 2 * (45 * 19^e * 107^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * 107^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum 107 f * divisorSum ys - 2 * (45 * 19^e * 107^f * number ys) :=
  solve_H1_pair (p := 19) (r := 107) (e := e) (f := f) (ys := ys) (gaps := gaps_p19_r107)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 91485) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 192) (n_cov := 76938) (last := 95) (L := [1, 3, 5, 9, 15, 19, 45, 57, 95]) (D := [107, 171, 285, 321, 535, 855, 963, 1605, 2033, 4815, 6099, 10165, 18297, 30495])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p19_r107_pl.down norun_p19_r107_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19_r107 (fun z hz h2 h3 => by simp only [gaps_p19_r107, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem prime_p19 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 19 < r) (hr_lt : r < 108)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 19^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 19^e * r^f * number ys) < 78 * powerSum 19 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 19^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 19 e * powerSum r f * divisorSum ys - 2 * (45 * 19^e * r^f * number ys)) ≤ 45 * 19^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 19 e * powerSum r f * divisorSum ys - 2 * (45 * 19^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 19 e * powerSum r f * divisorSum ys - 2 * (45 * 19^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 19^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 19 e * powerSum r f * divisorSum ys - 2 * (45 * 19^e * r^f * number ys) := by
  have hr_mem : r ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107] : List ℕ) := by
    have hchk : ∀ x < 108, 19 < x → x.Prime → x ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p19_r23 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p19_r29 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p19_r31 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p19_r37 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p19_r41 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p19_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p19_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p19_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_7 with rfl | hr_m_8
  · exact case_p19_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_8 with rfl | hr_m_9
  · exact case_p19_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_9 with rfl | hr_m_10
  · exact case_p19_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_10 with rfl | hr_m_11
  · exact case_p19_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_11 with rfl | hr_m_12
  · exact case_p19_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_12 with rfl | hr_m_13
  · exact case_p19_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_13 with rfl | hr_m_14
  · exact case_p19_r83 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_14 with rfl | hr_m_15
  · exact case_p19_r89 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_15 with rfl | hr_m_16
  · exact case_p19_r97 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_16 with rfl | hr_m_17
  · exact case_p19_r101 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_17 with rfl | hr_m_18
  · exact case_p19_r103 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_18; exact case_p19_r107 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p23_r29 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (29 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 29^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 29^f * number ys) < 78 * powerSum 23 e * powerSum 29 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 29^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 29 f * divisorSum ys - 2 * (45 * 23^e * 29^f * number ys)) ≤ 45 * 23^e * 29^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 29 f * divisorSum ys - 2 * (45 * 23^e * 29^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 29 f * divisorSum ys - 2 * (45 * 23^e * 29^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 29^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 29 f * divisorSum ys - 2 * (45 * 23^e * 29^f * number ys) :=
  solve_H1_pair (p := 23) (r := 29) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r29)
    (g := 22) (v_lo := 1) (r_len := 1) (minM := 30015) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 107) (n_cov := 26122) (last := 45) (L := [1, 3, 5, 9, 15, 23, 29, 45]) (D := [69, 87, 115, 145, 207, 261, 345, 435, 667, 1035, 1305, 2001, 3335, 6003, 10005])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r29_pl.down norun_p23_r29_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r29 (fun z hz h2 h3 => by simp only [gaps_p23_r29, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r31 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (31 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 31^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 31^f * number ys) < 78 * powerSum 23 e * powerSum 31 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 31^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 31 f * divisorSum ys - 2 * (45 * 23^e * 31^f * number ys)) ≤ 45 * 23^e * 31^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 31 f * divisorSum ys - 2 * (45 * 23^e * 31^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 31 f * divisorSum ys - 2 * (45 * 23^e * 31^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 31^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 31 f * divisorSum ys - 2 * (45 * 23^e * 31^f * number ys) :=
  solve_H1_pair (p := 23) (r := 31) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r31)
    (g := 22) (v_lo := 1) (r_len := 1) (minM := 32085) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 109) (n_cov := 27796) (last := 45) (L := [1, 3, 5, 9, 15, 23, 31, 45]) (D := [69, 93, 115, 155, 207, 279, 345, 465, 713, 1035, 1395, 2139, 3565, 6417, 10695])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r31_pl.down norun_p23_r31_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r31 (fun z hz h2 h3 => by simp only [gaps_p23_r31, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r37 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (37 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 37^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 37^f * number ys) < 78 * powerSum 23 e * powerSum 37 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 37^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 37 f * divisorSum ys - 2 * (45 * 23^e * 37^f * number ys)) ≤ 45 * 23^e * 37^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 37 f * divisorSum ys - 2 * (45 * 23^e * 37^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 37 f * divisorSum ys - 2 * (45 * 23^e * 37^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 37^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 37 f * divisorSum ys - 2 * (45 * 23^e * 37^f * number ys) :=
  solve_H1_pair (p := 23) (r := 37) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r37)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 38295) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 103) (n_cov := 32806) (last := 45) (L := [1, 3, 5, 9, 15, 23, 37, 45]) (D := [69, 111, 115, 185, 207, 333, 345, 555, 851, 1035, 1665, 2553, 4255, 7659, 12765])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r37_pl.down norun_p23_r37_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r37 (fun z hz h2 h3 => by simp only [gaps_p23_r37, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r41 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 41^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 41^f * number ys) < 78 * powerSum 23 e * powerSum 41 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 41^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 41 f * divisorSum ys - 2 * (45 * 23^e * 41^f * number ys)) ≤ 45 * 23^e * 41^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 41 f * divisorSum ys - 2 * (45 * 23^e * 41^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 41 f * divisorSum ys - 2 * (45 * 23^e * 41^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 41^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 41 f * divisorSum ys - 2 * (45 * 23^e * 41^f * number ys) :=
  solve_H1_pair (p := 23) (r := 41) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r41)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 42435) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 107) (n_cov := 36154) (last := 45) (L := [1, 3, 5, 9, 15, 23, 41, 45]) (D := [69, 115, 123, 205, 207, 345, 369, 615, 943, 1035, 1845, 2829, 4715, 8487, 14145])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r41_pl.down norun_p23_r41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r41 (fun z hz h2 h3 => by simp only [gaps_p23_r41, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 43^f * number ys) < 78 * powerSum 23 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 43 f * divisorSum ys - 2 * (45 * 23^e * 43^f * number ys)) ≤ 45 * 23^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 43 f * divisorSum ys - 2 * (45 * 23^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 43 f * divisorSum ys - 2 * (45 * 23^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 43 f * divisorSum ys - 2 * (45 * 23^e * 43^f * number ys) :=
  solve_H1_pair (p := 23) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r43)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 44505) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 109) (n_cov := 37828) (last := 45) (L := [1, 3, 5, 9, 15, 23, 43, 45]) (D := [69, 115, 129, 207, 215, 345, 387, 645, 989, 1035, 1935, 2967, 4945, 8901, 14835])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r43_pl.down norun_p23_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r43 (fun z hz h2 h3 => by simp only [gaps_p23_r43, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 47^f * number ys) < 78 * powerSum 23 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 47 f * divisorSum ys - 2 * (45 * 23^e * 47^f * number ys)) ≤ 45 * 23^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 47 f * divisorSum ys - 2 * (45 * 23^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 47 f * divisorSum ys - 2 * (45 * 23^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 47 f * divisorSum ys - 2 * (45 * 23^e * 47^f * number ys) :=
  solve_H1_pair (p := 23) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r47)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 48645) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 113) (n_cov := 41176) (last := 47) (L := [1, 3, 5, 9, 15, 23, 45, 47]) (D := [69, 115, 141, 207, 235, 345, 423, 705, 1035, 1081, 2115, 3243, 5405, 9729, 16215])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r47_pl.down norun_p23_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r47 (fun z hz h2 h3 => by simp only [gaps_p23_r47, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 53^f * number ys) < 78 * powerSum 23 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 53 f * divisorSum ys - 2 * (45 * 23^e * 53^f * number ys)) ≤ 45 * 23^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 53 f * divisorSum ys - 2 * (45 * 23^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 53 f * divisorSum ys - 2 * (45 * 23^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 53 f * divisorSum ys - 2 * (45 * 23^e * 53^f * number ys) :=
  solve_H1_pair (p := 23) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r53)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 54855) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 119) (n_cov := 46198) (last := 53) (L := [1, 3, 5, 9, 15, 23, 45, 53]) (D := [69, 115, 159, 207, 265, 345, 477, 795, 1035, 1219, 2385, 3657, 6095, 10971, 18285])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r53_pl.down norun_p23_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r53 (fun z hz h2 h3 => by simp only [gaps_p23_r53, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 59^f * number ys) < 78 * powerSum 23 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 59 f * divisorSum ys - 2 * (45 * 23^e * 59^f * number ys)) ≤ 45 * 23^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 59 f * divisorSum ys - 2 * (45 * 23^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 59 f * divisorSum ys - 2 * (45 * 23^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 59 f * divisorSum ys - 2 * (45 * 23^e * 59^f * number ys) :=
  solve_H1_pair (p := 23) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r59)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 61065) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 125) (n_cov := 51220) (last := 59) (L := [1, 3, 5, 9, 15, 23, 45, 59]) (D := [69, 115, 177, 207, 295, 345, 531, 885, 1035, 1357, 2655, 4071, 6785, 12213, 20355])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r59_pl.down norun_p23_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r59 (fun z hz h2 h3 => by simp only [gaps_p23_r59, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 61^f * number ys) < 78 * powerSum 23 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 61 f * divisorSum ys - 2 * (45 * 23^e * 61^f * number ys)) ≤ 45 * 23^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 61 f * divisorSum ys - 2 * (45 * 23^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 61 f * divisorSum ys - 2 * (45 * 23^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 61 f * divisorSum ys - 2 * (45 * 23^e * 61^f * number ys) :=
  solve_H1_pair (p := 23) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r61)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 63135) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 127) (n_cov := 52894) (last := 61) (L := [1, 3, 5, 9, 15, 23, 45, 61]) (D := [69, 115, 183, 207, 305, 345, 549, 915, 1035, 1403, 2745, 4209, 7015, 12627, 21045])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r61_pl.down norun_p23_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r61 (fun z hz h2 h3 => by simp only [gaps_p23_r61, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 67^f * number ys) < 78 * powerSum 23 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 67 f * divisorSum ys - 2 * (45 * 23^e * 67^f * number ys)) ≤ 45 * 23^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 67 f * divisorSum ys - 2 * (45 * 23^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 67 f * divisorSum ys - 2 * (45 * 23^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 67 f * divisorSum ys - 2 * (45 * 23^e * 67^f * number ys) :=
  solve_H1_pair (p := 23) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r67)
    (g := 34) (v_lo := 1) (r_len := 1) (minM := 69345) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 133) (n_cov := 57916) (last := 67) (L := [1, 3, 5, 9, 15, 23, 45, 67]) (D := [69, 115, 201, 207, 335, 345, 603, 1005, 1035, 1541, 3015, 4623, 7705, 13869, 23115])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r67_pl.down norun_p23_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r67 (fun z hz h2 h3 => by simp only [gaps_p23_r67, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 71^f * number ys) < 78 * powerSum 23 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 71 f * divisorSum ys - 2 * (45 * 23^e * 71^f * number ys)) ≤ 45 * 23^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 71 f * divisorSum ys - 2 * (45 * 23^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 71 f * divisorSum ys - 2 * (45 * 23^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 71 f * divisorSum ys - 2 * (45 * 23^e * 71^f * number ys) :=
  solve_H1_pair (p := 23) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r71)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 73485) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 288) (n_cov := 61231) (last := 115) (L := [1, 3, 5, 9, 15, 23, 45, 69, 71, 115]) (D := [207, 213, 345, 355, 639, 1035, 1065, 1633, 3195, 4899, 8165, 14697, 24495])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r71_pl.down norun_p23_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r71 (fun z hz h2 h3 => by simp only [gaps_p23_r71, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 73^f * number ys) < 78 * powerSum 23 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 73 f * divisorSum ys - 2 * (45 * 23^e * 73^f * number ys)) ≤ 45 * 23^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 73 f * divisorSum ys - 2 * (45 * 23^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 73 f * divisorSum ys - 2 * (45 * 23^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 73 f * divisorSum ys - 2 * (45 * 23^e * 73^f * number ys) :=
  solve_H1_pair (p := 23) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r73)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 75555) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 290) (n_cov := 62905) (last := 115) (L := [1, 3, 5, 9, 15, 23, 45, 69, 73, 115]) (D := [207, 219, 345, 365, 657, 1035, 1095, 1679, 3285, 5037, 8395, 15111, 25185])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r73_pl.down norun_p23_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r73 (fun z hz h2 h3 => by simp only [gaps_p23_r73, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 79^f * number ys) < 78 * powerSum 23 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 79 f * divisorSum ys - 2 * (45 * 23^e * 79^f * number ys)) ≤ 45 * 23^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 79 f * divisorSum ys - 2 * (45 * 23^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 79 f * divisorSum ys - 2 * (45 * 23^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 79 f * divisorSum ys - 2 * (45 * 23^e * 79^f * number ys) :=
  solve_H1_pair (p := 23) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r79)
    (g := 182) (v_lo := 3) (r_len := 1) (minM := 81765) (mult := 8) (capB := 90000000000)
    (mr := 3) (k := 625) (n_cov := 67812) (last := 237) (L := [1, 3, 5, 9, 15, 23, 45, 69, 79, 115, 207, 237]) (D := [345, 395, 711, 1035, 1185, 1817, 3555, 5451, 9085, 16353, 27255])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r79_pl.down norun_p23_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r79 (fun z hz h2 h3 => by simp only [gaps_p23_r79, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r83 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 83^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 83^f * number ys) < 78 * powerSum 23 e * powerSum 83 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 83^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 83 f * divisorSum ys - 2 * (45 * 23^e * 83^f * number ys)) ≤ 45 * 23^e * 83^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 83 f * divisorSum ys - 2 * (45 * 23^e * 83^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 83 f * divisorSum ys - 2 * (45 * 23^e * 83^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 83^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 83 f * divisorSum ys - 2 * (45 * 23^e * 83^f * number ys) :=
  solve_H1_pair (p := 23) (r := 83) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r83)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 85905) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 185) (n_cov := 71275) (last := 83) (L := [1, 3, 5, 9, 15, 23, 45, 69, 83]) (D := [115, 207, 249, 345, 415, 747, 1035, 1245, 1909, 3735, 5727, 9545, 17181, 28635])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r83_pl.down norun_p23_r83_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r83 (fun z hz h2 h3 => by simp only [gaps_p23_r83, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r89 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 89^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 89^f * number ys) < 78 * powerSum 23 e * powerSum 89 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 89^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 89 f * divisorSum ys - 2 * (45 * 23^e * 89^f * number ys)) ≤ 45 * 23^e * 89^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 89 f * divisorSum ys - 2 * (45 * 23^e * 89^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 89 f * divisorSum ys - 2 * (45 * 23^e * 89^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 89^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 89 f * divisorSum ys - 2 * (45 * 23^e * 89^f * number ys) :=
  solve_H1_pair (p := 23) (r := 89) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r89)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 92115) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 191) (n_cov := 76297) (last := 89) (L := [1, 3, 5, 9, 15, 23, 45, 69, 89]) (D := [115, 207, 267, 345, 445, 801, 1035, 1335, 2047, 4005, 6141, 10235, 18423, 30705])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r89_pl.down norun_p23_r89_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r89 (fun z hz h2 h3 => by simp only [gaps_p23_r89, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p23_r97 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (97 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * 97^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * 97^f * number ys) < 78 * powerSum 23 e * powerSum 97 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * 97^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum 97 f * divisorSum ys - 2 * (45 * 23^e * 97^f * number ys)) ≤ 45 * 23^e * 97^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum 97 f * divisorSum ys - 2 * (45 * 23^e * 97^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum 97 f * divisorSum ys - 2 * (45 * 23^e * 97^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * 97^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum 97 f * divisorSum ys - 2 * (45 * 23^e * 97^f * number ys) :=
  solve_H1_pair (p := 23) (r := 97) (e := e) (f := f) (ys := ys) (gaps := gaps_p23_r97)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 100395) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 199) (n_cov := 82993) (last := 97) (L := [1, 3, 5, 9, 15, 23, 45, 69, 97]) (D := [115, 207, 291, 345, 485, 873, 1035, 1455, 2231, 4365, 6693, 11155, 20079, 33465])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p23_r97_pl.down norun_p23_r97_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23_r97 (fun z hz h2 h3 => by simp only [gaps_p23_r97, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem prime_p23 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 23 < r) (hr_lt : r < 99)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 23^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 23^e * r^f * number ys) < 78 * powerSum 23 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 23^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 23 e * powerSum r f * divisorSum ys - 2 * (45 * 23^e * r^f * number ys)) ≤ 45 * 23^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 23 e * powerSum r f * divisorSum ys - 2 * (45 * 23^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 23 e * powerSum r f * divisorSum ys - 2 * (45 * 23^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 23^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 23 e * powerSum r f * divisorSum ys - 2 * (45 * 23^e * r^f * number ys) := by
  have hr_mem : r ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
    have hchk : ∀ x < 99, 23 < x → x.Prime → x ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p23_r29 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p23_r31 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p23_r37 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p23_r41 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p23_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p23_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p23_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p23_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_7 with rfl | hr_m_8
  · exact case_p23_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_8 with rfl | hr_m_9
  · exact case_p23_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_9 with rfl | hr_m_10
  · exact case_p23_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_10 with rfl | hr_m_11
  · exact case_p23_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_11 with rfl | hr_m_12
  · exact case_p23_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_12 with rfl | hr_m_13
  · exact case_p23_r83 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_13 with rfl | hr_m_14
  · exact case_p23_r89 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_14; exact case_p23_r97 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hb5 : b.factorization 5 = 1) (hor : 17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b)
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
  have hv5 : 1 ≤ v5 := tail.2.2.2.2.1
  have hv5_fac : v5 = b.factorization 5 := by
    have hmem : (5, v5) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hn5 : v5 = n.factorization 5 := (mem_primeCoordinates.mp hmem).2
    rw [hn5]; dsimp only [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simp [q5.ne]
  have sorted1 : xs1.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted).2
  have tail1_7 : TailFits 7 xs1 := tail.2.2.2.2.2
  have len1 : 4 ≤ xs1.length := by simp only [List.length_cons] at len; omega
  have single1 : LastSingle xs1 := by
    cases xs1 with
    | nil => simp at len1
    | cons _ _ => exact single
  obtain _ | ⟨⟨p, e⟩, xs2⟩ := xs1
  · simp at len1
  have hp_ge17 : 17 ≤ p := by
    have hpmem : (p, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpr : p.Prime := tail1_7.2.2.1
    have hpdvd : p ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
    have hp_lt_q : p < q := by
      have hqmem' : (q, n.factorization q) ∈ (p, e) :: xs2 := by
        rcases List.mem_cons.mp qmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · exact h
      rcases List.mem_cons.mp hqmem' with h | h
      · have hpeq : p = q := (congrArg Prod.fst h).symm
        have hlen_gt : 1 < ((p, e) :: xs2).length := by omega
        obtain _ | ⟨y, _⟩ := xs2
        · simp at hlen_gt
        have hy_gt : p < y.1 := (List.pairwise_cons.mp sorted1).1 y List.mem_cons_self
        have hy_le : y.1 ≤ q := xmax y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        omega
      · exact (List.pairwise_cons.mp sorted1).1 _ h
    have hpb : p ∣ b := by
      rcases hpr.dvd_mul.mp hpdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h; omega
    have h7 : 7 ≤ p := tail1_7.1
    obtain ⟨kp, hkp⟩ := tail1_7.2.2.2.1
    have : p ≠ 7 := fun h => hn7b (h ▸ hpb)
    have : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have : p ≠ 11 := fun h => hn11b (h ▸ hpb)
    have : p ≠ 13 := fun h => hn13b (h ▸ hpb)
    have : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    omega
  have tail1 : TailFits 17 ((p, e) :: xs2) := ⟨hp_ge17, by omega, tail1_7.2.2⟩
  have tail2 : TailFits (p + 2) xs2 := tail1.2.2.2.2.2
  have hp_pr : p.Prime := tail1.2.2.1
  have he_pos : 1 ≤ e := tail1.2.2.2.2.1
  have len2 : 3 ≤ xs2.length := by simp only [List.length_cons] at len1; omega
  have single2 : LastSingle xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons _ _ => exact single1
  obtain ⟨ne, sig, half⟩ := cofactor_facts_45 bound odd abundant primitive hn3 hv5 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have h2_E : 2 ∣ ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) := by
    have h2_div : 2 ∣ divisorSum ((p, e) :: xs2) :=
      two_dvd_divisorSum_of_lastSingle (List.cons_ne_nil _ _) tail1 single1
    have h2_sig : 2 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]; exact dvd_mul_of_dvd_right h2_div _
    exact Nat.dvd_sub h2_sig (dvd_mul_right 2 (b * q))
  have lu1 : ((p, e) :: xs2).length ≤ 12 := by
    by_contra! bad
    have h0 : 45 * pMin 17 13 ≤ b * q := by
      rw [ne]
      have h5p : 5 ≤ 5^v5 := Nat.le_self_pow (by omega) 5
      have hm_ge : 45 ≤ 9 * 5^v5 := by linarith [Nat.mul_le_mul_left 9 h5p]
      have hpm : pMin 17 13 ≤ number ((p, e) :: xs2) :=
        (pMin_mono_length (by decide : 1 ≤ 17) (by omega)).trans (pMin_le tail1)
      exact Nat.mul_le_mul hm_ge hpm
    exact (by decide +kernel : ¬ 45 * pMin 17 13 < 10^21) (h0.trans_lt bound)
  have hge7_of_gt17 : 19 ≤ p → 4 ≤ xs2.length := by
    intro hp19
    have hn11n : ¬ 11 ∣ b * q := by
      intro hd
      have hmem : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · have := (List.pairwise_cons.mp sorted1).1 _ h; dsimp only at this; omega
    have hn17n : ¬ 17 ∣ b * q := by
      intro hd
      have hmem : (17, n.factorization 17) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · have := (List.pairwise_cons.mp sorted1).1 _ h; dsimp only at this; omega
    have hne6 : (b * q).primeFactors.card ≠ 6 := fun h => by
      rcases h6 h with h11 | h17
      · exact hn11n h11
      · exact hn17n h17
    have hcard := primeCoordinates_length n
    rw [coords] at hcard; dsimp only [n] at hcard
    simp only [List.length_cons] at hcard
    omega

  have hv5_1 : v5 = 1 := by omega
  subst hv5_1
  have h45_eq : 9 * 5^1 = 45 := by decide
  have h78_eq : 13 * powerSum 5 1 = 78 := by decide
  rw [h45_eq] at ne
  rw [h78_eq] at sig
  obtain _ | ⟨⟨r, f⟩, ys⟩ := xs2
  · simp at len2
  have ⟨hpr_2, _, hr_pr, _hr_odd, hf_pos, tail_ys⟩ := tail2
  have hpr : p < r := by omega
  have hys_ne : ys ≠ [] := by intro h; rw [h] at len2; simp at len2
  have single_ys : LastSingle ys := by
    cases ys with
    | nil => exact absurd rfl hys_ne
    | cons _ _ => exact single2
  have hlu_ys : ys.length ≤ 12 := by simp only [List.length_cons] at lu1; omega
  have hmin_ys : (if p = 17 then 2 else 3) ≤ ys.length := by
    by_cases hp17 : p = 17
    · simp only [hp17, ↓reduceIte]; simp only [List.length_cons] at len2; omega
    · simp only [hp17, ↓reduceIte]
      have hp19 : 19 ≤ p := by
        obtain ⟨kp, hkp⟩ := tail1.2.2.2.1; omega
      have h4 := hge7_of_gt17 hp19
      simp only [List.length_cons] at h4; omega
  have hp_lt71 : p < 71 := by
    by_contra! hp71
    have hr73 : 73 ≤ r := by omega
    have hys79 : TailFits 79 ys := by
      cases ys with
      | nil => exact absurd rfl hys_ne
      | cons y rest =>
        obtain ⟨hy_ge, _, hyp, hyo, hye, hyt⟩ := tail_ys
        have : y.1 ≠ 75 := fun h => by rw [h] at hyp; exact absurd hyp (by decide)
        have : y.1 ≠ 77 := fun h => by rw [h] at hyp; exact absurd hyp (by decide)
        obtain ⟨ky, hky⟩ := hyo
        exact ⟨by omega, by omega, hyp, ⟨ky, hky⟩, hye, hyt⟩
    have hys_le7 : ys.length ≤ 7 := by
      by_contra! h8
      have h0 : 45 * 71 * 73 * pMin 79 8 ≤ b * q := by
        rw [ne, number_cons, number_cons]
        have hpe : 71 ≤ p^e := hp71.trans (Nat.le_self_pow (by omega) p)
        have hrf : 73 ≤ r^f := hr73.trans (Nat.le_self_pow (by omega) r)
        have hpm : pMin 79 8 ≤ number ys := (pMin_mono_length (by decide : 1 ≤ 79) (by omega)).trans (pMin_le hys79)
        have h1 : 45 * 71 * 73 ≤ 45 * p^e * r^f := Nat.mul_le_mul (Nat.mul_le_mul_left 45 hpe) hrf
        calc 45 * 71 * 73 * pMin 79 8 ≤ 45 * p^e * r^f * number ys := Nat.mul_le_mul h1 hpm
          _ = 45 * (p^e * (r^f * number ys)) := by ring
      exact (by decide +kernel : ¬ 45 * 71 * 73 * pMin 79 8 < 10^21) (h0.trans_lt bound)
    have htail71 : TailFits 71 ((p, e) :: (r, f) :: ys) := ⟨hp71, by omega, tail1.2.2⟩
    have hrat := tail_ratio_bound (by decide : 2 ≤ 71) htail71
    have hlen9 : ((p, e) :: (r, f) :: ys).length ≤ 9 := by simp; omega
    have hrat9 : divisorSum ((p, e) :: (r, f) :: ys) * 70^9 ≤ number ((p, e) :: (r, f) :: ys) * 71^9 := by
      have hpow_le : 70 ^ (9 - ((p, e) :: (r, f) :: ys).length) ≤ 71 ^ (9 - ((p, e) :: (r, f) :: ys).length) :=
        Nat.pow_le_pow_left (by decide) _
      have h1 := Nat.mul_le_mul hrat hpow_le
      have e1 : 70 ^ ((p, e) :: (r, f) :: ys).length * 70 ^ (9 - ((p, e) :: (r, f) :: ys).length) = 70 ^ 9 := by
        rw [← pow_add, Nat.add_sub_of_le hlen9]
      have e2 : 71 ^ ((p, e) :: (r, f) :: ys).length * 71 ^ (9 - ((p, e) :: (r, f) :: ys).length) = 71 ^ 9 := by
        rw [← pow_add, Nat.add_sub_of_le hlen9]
      calc divisorSum ((p, e) :: (r, f) :: ys) * 70 ^ 9
          = divisorSum ((p, e) :: (r, f) :: ys) * 70 ^ ((p, e) :: (r, f) :: ys).length * 70 ^ (9 - ((p, e) :: (r, f) :: ys).length) := by rw [mul_assoc, e1]
        _ ≤ number ((p, e) :: (r, f) :: ys) * 71 ^ ((p, e) :: (r, f) :: ys).length * 71 ^ (9 - ((p, e) :: (r, f) :: ys).length) := h1
        _ = number ((p, e) :: (r, f) :: ys) * 71 ^ 9 := by rw [mul_assoc, e2]
    have h7890 : 78 * 71^9 < 90 * 70^9 := by norm_num
    have hnab : 78 * divisorSum ((p, e) :: (r, f) :: ys) < 90 * number ((p, e) :: (r, f) :: ys) := by
      have hmul : 78 * divisorSum ((p, e) :: (r, f) :: ys) * 70^9 < 90 * number ((p, e) :: (r, f) :: ys) * 70^9 := by
        have hpos_num : 0 < number ((p, e) :: (r, f) :: ys) := tail_pos tail1
        calc 78 * divisorSum ((p, e) :: (r, f) :: ys) * 70^9
            = 78 * (divisorSum ((p, e) :: (r, f) :: ys) * 70^9) := by ring
          _ ≤ 78 * (number ((p, e) :: (r, f) :: ys) * 71^9) := Nat.mul_le_mul_left 78 hrat9
          _ = number ((p, e) :: (r, f) :: ys) * (78 * 71^9) := by ring
          _ < number ((p, e) :: (r, f) :: ys) * (90 * 70^9) := Nat.mul_lt_mul_of_pos_left h7890 hpos_num
          _ = 90 * number ((p, e) :: (r, f) :: ys) * 70^9 := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    rw [sig, ne] at hab; omega
  have hne_pr : b * q = 45 * p^e * r^f * number ys := by rw [ne, number_cons, number_cons]; dsimp only; ring
  have hsig_pr : ∑ d ∈ (b * q).divisors, d = 78 * powerSum p e * powerSum r f * divisorSum ys := by
    have hds1 : divisorSum ((p, e) :: (r, f) :: ys) = powerSum p e * (powerSum r f * divisorSum ys) := rfl
    rw [sig, hds1]; ring
  have hnlt_pr : 45 * p^e * r^f * number ys < 10^21 := by rwa [← hne_pr]
  have hab_pr : 2 * (45 * p^e * r^f * number ys) < 78 * powerSum p e * powerSum r f * divisorSum ys := by
    rwa [← hne_pr, ← hsig_pr]
  have hprim_pr : ∀ d ∈ (45 * p^e * r^f * number ys).properDivisors, d.Deficient := by rwa [← hne_pr]
  have h4E_pr : 4 * (78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)) ≤ 45 * p^e * r^f * number ys := by
    rwa [← hne_pr, ← hsig_pr]
  have h2E_pr : 2 ∣ (78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)) := by
    rwa [← hne_pr, ← hsig_pr]
  have h3E_pr : 3 ∣ (78 * powerSum p e * powerSum r f * divisorSum ys - 2 * (45 * p^e * r^f * number ys)) := by
    have h3s : 3 ∣ ∑ d ∈ (b * q).divisors, d := by rw [sig]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 78) _
    have h3e := Nat.dvd_sub h3s (dvd_mul_of_dvd_right three_n 2)
    rwa [hsig_pr, hne_pr] at h3e
  have h_r_bound : ∀ {p0 K cp : ℕ}, 17 ≤ p0 → 13 * (K + 2) * p0 ≤ 15 * (K + 1) * (p0 - 1) →
      ceiling (45 * p0) (K + 2) 12 = cp → p = p0 → r < cp := by
    intro p0 K cp hp0 halg hceil hpeq
    subst hpeq
    have hmp_lt : 45 * p^e * number ((r, f) :: ys) < 10^21 := by rw [number_cons, ← mul_assoc]; exact hnlt_pr
    have hab_p : 2 * (45 * p^e * number ((r, f) :: ys)) < 78 * powerSum p e * divisorSum ((r, f) :: ys) := by
      have hds : divisorSum ((r, f) :: ys) = powerSum r f * divisorSum ys := rfl
      rw [hds, number_cons]; linarith [hab_pr]
    have hps_lt := powerSum_mul_pred_lt hp_pr.two_le e
    have hdf : 78 * powerSum p e < 2 * (45 * p^e) := by
      have h1 : 78 * (powerSum p e * (p - 1)) < 78 * (p * p^e) := Nat.mul_lt_mul_of_pos_left hps_lt (by decide)
      have h2 : 78 * p ≤ 90 * (p - 1) := by omega
      have h3 : 78 * powerSum p e * (p - 1) < 2 * (45 * p^e) * (p - 1) := by
        calc 78 * powerSum p e * (p - 1)
            = 78 * (powerSum p e * (p - 1)) := by ring
          _ < 78 * (p * p^e) := h1
          _ = (78 * p) * p^e := by ring
          _ ≤ (90 * (p - 1)) * p^e := Nat.mul_le_mul_right (p^e) h2
          _ = 2 * (45 * p^e) * (p - 1) := by ring
      exact Nat.lt_of_mul_lt_mul_right h3
    have hdiv_le : 78 * powerSum p e / (2 * (45 * p^e) - 78 * powerSum p e) ≤ K := by
      have hdp : 0 < 2 * (45 * p^e) - 78 * powerSum p e := by omega
      have hlt_k : 78 * powerSum p e < (K + 1) * (2 * (45 * p^e) - 78 * powerSum p e) := by
        have hgoal_mul : (K + 2) * (78 * powerSum p e) * (p - 1) < 2 * (K + 1) * (45 * p^e) * (p - 1) := by
          have h1 : (K + 2) * (78 * powerSum p e) * (p - 1) = (K + 2) * 78 * (powerSum p e * (p - 1)) := by ring
          have h2 : (K + 2) * 78 * (powerSum p e * (p - 1)) < (K + 2) * 78 * (p * p^e) :=
            Nat.mul_lt_mul_of_pos_left hps_lt (by positivity)
          have h3 : (K + 2) * 78 * p ≤ 2 * (K + 1) * 45 * (p - 1) := by linarith [halg]
          have h4 : (K + 2) * 78 * (p * p^e) ≤ 2 * (K + 1) * (45 * p^e) * (p - 1) := by
            calc (K + 2) * 78 * (p * p^e)
                = ((K + 2) * 78 * p) * p^e := by ring
              _ ≤ (2 * (K + 1) * 45 * (p - 1)) * p^e := Nat.mul_le_mul_right (p^e) h3
              _ = 2 * (K + 1) * (45 * p^e) * (p - 1) := by ring
          omega
        have hlt2 : (K + 2) * (78 * powerSum p e) < 2 * (K + 1) * (45 * p^e) := Nat.lt_of_mul_lt_mul_right hgoal_mul
        have hsub : (K + 1) * (2 * (45 * p^e) - 78 * powerSum p e) + (K + 1) * (78 * powerSum p e) = (K + 1) * (2 * (45 * p^e)) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdf.le]
        have hlin : (K + 2) * (78 * powerSum p e) = 78 * powerSum p e + (K + 1) * (78 * powerSum p e) := by ring
        have hrhs : 2 * (K + 1) * (45 * p^e) = (K + 1) * (2 * (45 * p^e)) := by ring
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdp).mpr hlt_k)
    have hsu := (single_upper tail2 hab_p hdf rfl).1
    have hsu_K : r < (ys.length + 1) * (K + 2) :=
      hsu.trans_le (Nat.mul_le_mul_left _ (by omega))
    have hpow_lim : 45 * p * r ^ (ys.length + 1) < 10^21 := by
      have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
      have h1 : 45 * p * r ^ (ys.length + 1) ≤ 45 * p^e * number ((r, f) :: ys) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 45 hpe) (power_min tail2)
      exact h1.trans_lt hmp_lt
    have hlu2 : ys.length + 1 ≤ 12 := by simp only [List.length_cons] at lu1; omega
    have hcup := ceiling_bound hlu2 hr_pr.pos hpow_lim hsu_K
    rwa [hceil] at hcup
  rw [hsig_pr, hne_pr]
  have hp_le23 : p ≤ 23 := by
    have hmem_le : ∀ r', 7 ≤ r' → r'.Prime → r' ∣ b → p ≤ r' := by
      intro r' hr'7 hr' hrb
      have hrm : (r', n.factorization r') ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr', dvd_mul_of_dvd_left hrb _, np.ne'⟩, rfl⟩
      rw [coords] at hrm
      rcases List.mem_cons.mp hrm with h | h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · exact ((List.pairwise_cons.mp sorted1).1 _ h).le
    rcases hor with d17 | d19 | d23
    · exact (hmem_le 17 (by decide) (by decide) d17).trans (by decide)
    · exact (hmem_le 19 (by decide) (by decide) d19).trans (by decide)
    · exact hmem_le 23 (by decide) (by decide) d23
  have hp_mem : p = 17 ∨ p = 19 ∨ p = 23 := by
    have hchk : ∀ x ≤ 23, 17 ≤ x → x.Prime → x = 17 ∨ x = 19 ∨ x = 23 := by decide +kernel
    exact hchk p hp_le23 hp_ge17 hp_pr
  rcases hp_mem with rfl | hp_m_0
  · exact prime_p17 e r f ys hr_pr hpr (h_r_bound (p0 := 17) (K := 11) (cp := 104) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_0 with rfl | hp_m_1
  · exact prime_p19 e r f ys hr_pr hpr (h_r_bound (p0 := 19) (K := 10) (cp := 108) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  · subst hp_m_1; exact prime_p23 e r f ys hr_pr hpr (h_r_bound (p0 := 23) (K := 9) (cp := 99) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hor hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hor hb hq largest bound odd abundant primitive three_n hgt4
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
