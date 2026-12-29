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

def scanBoot_p29_r31 (m s : ℕ) : Bool := powers 31 90000000000 m s (bootGen 40455 8 90000000000 8 33)
def scanBoot_p29_r37 (m s : ℕ) : Bool := powers 37 95000000000 m s (bootGen 48285 9 95000000000 8 39)
def scanWalk_p29_r37_36 (m s : ℕ) : Bool := powers 37 1000000000000000000000 m s (walk 36 12 3 39)
def scanBoot_p29_r41 (m s : ℕ) : Bool := powers 41 78000000000 m s (bootGen 53505 6 78000000000 8 43)
def scanWalk_p29_r41_36 (m s : ℕ) : Bool := powers 41 1000000000000000000000 m s (walk 36 12 3 43)
def scanBoot_p29_r43 (m s : ℕ) : Bool := powers 43 71000000000 m s (bootGen 56115 5 71000000000 8 45)
def scanWalk_p29_r43_36 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 36 12 3 45)
def scanBoot_p29_r47 (m s : ℕ) : Bool := powers 47 90000000000 m s (bootGen 61335 8 90000000000 8 49)
def scanWalk_p29_r47_36 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 36 12 3 49)
def scanBoot_p29_r53 (m s : ℕ) : Bool := powers 53 71000000000 m s (bootGen 69165 5 71000000000 8 55)
def scanWalk_p29_r53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 3 55)
def scanBoot_p29_r59 (m s : ℕ) : Bool := powers 59 78000000000 m s (bootGen 76995 6 78000000000 8 61)
def scanWalk_p29_r59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 3 61)
def scanBoot_p29_r61 (m s : ℕ) : Bool := powers 61 71000000000 m s (bootGen 79605 5 71000000000 8 63)
def scanWalk_p29_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanBoot_p29_r67 (m s : ℕ) : Bool := powers 67 71000000000 m s (bootGen 87435 5 71000000000 8 69)
def scanWalk_p29_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanBoot_p29_r71 (m s : ℕ) : Bool := powers 71 71000000000 m s (bootGen 92655 5 71000000000 8 73)
def scanWalk_p29_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanBoot_p29_r73 (m s : ℕ) : Bool := powers 73 78000000000 m s (bootGen 95265 6 78000000000 8 75)
def scanWalk_p29_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanBoot_p29_r79 (m s : ℕ) : Bool := powers 79 78000000000 m s (bootGen 103095 6 78000000000 8 81)
def scanWalk_p29_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanBoot_p29_r83 (m s : ℕ) : Bool := powers 83 78000000000 m s (bootGen 108315 6 78000000000 8 85)
def scanWalk_p29_r83_36 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 36 12 3 85)
def scanBoot_p29_r89 (m s : ℕ) : Bool := powers 89 90000000000 m s (bootGen 116145 8 90000000000 8 91)
def scanWalk_p29_r89_36 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 36 12 3 91)
def scanWalk_p29_r89_216 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 216 12 3 91)
def scanBoot_p31_r37 (m s : ℕ) : Bool := powers 37 71000000000 m s (bootGen 51615 5 71000000000 8 39)
def scanBoot_p31_r41 (m s : ℕ) : Bool := powers 41 78000000000 m s (bootGen 57195 6 78000000000 8 43)
def scanBoot_p31_r43 (m s : ℕ) : Bool := powers 43 71000000000 m s (bootGen 59985 5 71000000000 8 45)
def scanWalk_p31_r43_42 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 42 12 3 45)
def scanBoot_p31_r47 (m s : ℕ) : Bool := powers 47 71000000000 m s (bootGen 65565 5 71000000000 8 49)
def scanWalk_p31_r47_42 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 42 12 3 49)
def scanBoot_p31_r53 (m s : ℕ) : Bool := powers 53 71000000000 m s (bootGen 73935 5 71000000000 8 55)
def scanWalk_p31_r53_42 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 42 12 3 55)
def scanBoot_p31_r59 (m s : ℕ) : Bool := powers 59 71000000000 m s (bootGen 82305 5 71000000000 8 61)
def scanWalk_p31_r59_42 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 42 12 3 61)
def scanBoot_p31_r61 (m s : ℕ) : Bool := powers 61 78000000000 m s (bootGen 85095 6 78000000000 8 63)
def scanWalk_p31_r61_42 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 42 12 3 63)
def scanBoot_p31_r67 (m s : ℕ) : Bool := powers 67 71000000000 m s (bootGen 93465 5 71000000000 8 69)
def scanWalk_p31_r67_42 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 42 12 3 69)
def scanBoot_p31_r71 (m s : ℕ) : Bool := powers 71 71000000000 m s (bootGen 99045 5 71000000000 8 73)
def scanWalk_p31_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanBoot_p31_r73 (m s : ℕ) : Bool := powers 73 78000000000 m s (bootGen 101835 6 78000000000 8 75)
def scanWalk_p31_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanBoot_p31_r79 (m s : ℕ) : Bool := powers 79 71000000000 m s (bootGen 110205 5 71000000000 8 81)
def scanWalk_p31_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanBoot_p31_r83 (m s : ℕ) : Bool := powers 83 71000000000 m s (bootGen 115785 5 71000000000 8 85)
def scanWalk_p31_r83_42 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 42 12 3 85)
def scanBoot_p31_r89 (m s : ℕ) : Bool := powers 89 78000000000 m s (bootGen 124155 6 78000000000 8 91)
def scanWalk_p31_r89_42 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 42 12 3 91)
def scanBoot_p37_r41 (m s : ℕ) : Bool := powers 41 110000000000 m s (bootGen 68265 12 110000000000 8 43)
def scanWalk_p37_r41_36 (m s : ℕ) : Bool := powers 41 1000000000000000000000 m s (walk 36 12 3 43)
def scanBoot_p37_r43 (m s : ℕ) : Bool := powers 43 105000000000 m s (bootGen 71595 11 105000000000 8 45)
def scanWalk_p37_r43_36 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 36 12 3 45)
def scanBoot_p37_r47 (m s : ℕ) : Bool := powers 47 105000000000 m s (bootGen 78255 11 105000000000 8 49)
def scanWalk_p37_r47_36 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 36 12 3 49)
def scanBoot_p37_r53 (m s : ℕ) : Bool := powers 53 105000000000 m s (bootGen 88245 11 105000000000 8 55)
def scanWalk_p37_r53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 3 55)
def scanWalk_p37_r53_84 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 84 12 3 55)
def scanBoot_p37_r59 (m s : ℕ) : Bool := powers 59 95000000000 m s (bootGen 98235 9 95000000000 8 61)
def scanWalk_p37_r59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 3 61)
def scanBoot_p37_r61 (m s : ℕ) : Bool := powers 61 105000000000 m s (bootGen 101565 11 105000000000 8 63)
def scanWalk_p37_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanWalk_p37_r61_150 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 150 12 3 63)
def scanBoot_p37_r67 (m s : ℕ) : Bool := powers 67 105000000000 m s (bootGen 111555 11 105000000000 8 69)
def scanWalk_p37_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanBoot_p37_r71 (m s : ℕ) : Bool := powers 71 105000000000 m s (bootGen 118215 11 105000000000 8 73)
def scanWalk_p37_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p37_r71_150 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 150 12 3 73)
def scanBoot_p37_r73 (m s : ℕ) : Bool := powers 73 95000000000 m s (bootGen 121545 9 95000000000 8 75)
def scanWalk_p37_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p37_r73_84 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 84 12 3 75)
def scanWalk_p37_r73_108 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 108 12 3 75)
def scanBoot_p37_r79 (m s : ℕ) : Bool := powers 79 105000000000 m s (bootGen 131535 11 105000000000 8 81)
def scanWalk_p37_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p37_r79_150 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 150 12 3 81)
def scanWalk_p37_r79_192 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 192 12 3 81)
def scanBoot_p37_r83 (m s : ℕ) : Bool := powers 83 105000000000 m s (bootGen 138195 11 105000000000 8 85)
def scanWalk_p37_r83_36 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 36 12 3 85)
def scanBoot_p37_r89 (m s : ℕ) : Bool := powers 89 105000000000 m s (bootGen 148185 11 105000000000 8 91)
def scanWalk_p37_r89_36 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 36 12 3 91)
def scanWalk_p37_r89_84 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 84 12 3 91)
def scanBoot_p41_r43 (m s : ℕ) : Bool := powers 43 135000000000 m s (bootGen 79335 18 135000000000 8 45)
def scanWalk_p41_r43_36 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 36 12 3 45)
def scanBoot_p41_r47 (m s : ℕ) : Bool := powers 47 131000000000 m s (bootGen 86715 17 131000000000 8 49)
def scanWalk_p41_r47_36 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 36 12 3 49)
def scanWalk_p41_r47_84 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 84 12 3 49)
def scanBoot_p41_r53 (m s : ℕ) : Bool := powers 53 142000000000 m s (bootGen 97785 20 142000000000 8 55)
def scanWalk_p41_r53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 3 55)
def scanWalk_p41_r53_84 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 84 12 3 55)
def scanWalk_p41_r53_120 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 120 12 3 55)
def scanBoot_p41_r59 (m s : ℕ) : Bool := powers 59 135000000000 m s (bootGen 108855 18 135000000000 8 61)
def scanWalk_p41_r59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 3 61)
def scanWalk_p41_r59_216 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 216 12 3 61)
def scanBoot_p41_r61 (m s : ℕ) : Bool := powers 61 131000000000 m s (bootGen 112545 17 131000000000 8 63)
def scanWalk_p41_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanBoot_p41_r67 (m s : ℕ) : Bool := powers 67 131000000000 m s (bootGen 123615 17 131000000000 8 69)
def scanWalk_p41_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanBoot_p41_r71 (m s : ℕ) : Bool := powers 71 131000000000 m s (bootGen 130995 17 131000000000 8 73)
def scanWalk_p41_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p41_r71_108 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 108 12 3 73)
def scanBoot_p41_r73 (m s : ℕ) : Bool := powers 73 131000000000 m s (bootGen 134685 17 131000000000 8 75)
def scanWalk_p41_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p41_r73_84 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 84 12 3 75)
def scanWalk_p41_r73_108 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 108 12 3 75)
def scanBoot_p41_r79 (m s : ℕ) : Bool := powers 79 131000000000 m s (bootGen 145755 17 131000000000 8 81)
def scanWalk_p41_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p41_r79_162 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 162 12 3 81)
def scanWalk_p41_r79_204 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 204 12 3 81)
def scanBoot_p43_r47 (m s : ℕ) : Bool := powers 47 142000000000 m s (bootGen 90945 20 142000000000 8 49)
def scanWalk_p43_r47_36 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 36 12 3 49)
def scanWalk_p43_r47_42 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 42 12 3 49)
def scanWalk_p43_r47_84 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 84 12 3 49)
def scanWalk_p43_r47_126 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 126 12 3 49)
def scanBoot_p43_r53 (m s : ℕ) : Bool := powers 53 142000000000 m s (bootGen 102555 20 142000000000 8 55)
def scanWalk_p43_r53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 3 55)
def scanWalk_p43_r53_42 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 42 12 3 55)
def scanWalk_p43_r53_84 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 84 12 3 55)
def scanWalk_p43_r53_90 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 90 12 3 55)
def scanBoot_p43_r59 (m s : ℕ) : Bool := powers 59 145000000000 m s (bootGen 114165 21 145000000000 8 61)
def scanWalk_p43_r59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 3 61)
def scanWalk_p43_r59_42 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 42 12 3 61)
def scanWalk_p43_r59_90 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 90 12 3 61)
def scanBoot_p43_r61 (m s : ℕ) : Bool := powers 61 142000000000 m s (bootGen 118035 20 142000000000 8 63)
def scanWalk_p43_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanWalk_p43_r61_42 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 42 12 3 63)
def scanBoot_p43_r67 (m s : ℕ) : Bool := powers 67 142000000000 m s (bootGen 129645 20 142000000000 8 69)
def scanWalk_p43_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanWalk_p43_r67_42 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 42 12 3 69)
def scanBoot_p43_r71 (m s : ℕ) : Bool := powers 71 142000000000 m s (bootGen 137385 20 142000000000 8 73)
def scanWalk_p43_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p43_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanBoot_p43_r73 (m s : ℕ) : Bool := powers 73 152000000000 m s (bootGen 141255 23 152000000000 8 75)
def scanWalk_p43_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p43_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanWalk_p43_r73_84 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 84 12 3 75)
def scanWalk_p43_r73_114 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 114 12 3 75)
def scanWalk_p43_r73_168 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 168 12 3 75)
def scanBoot_p43_r79 (m s : ℕ) : Bool := powers 79 142000000000 m s (bootGen 152865 20 142000000000 8 81)
def scanWalk_p43_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p43_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanWalk_p43_r79_90 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 90 12 3 81)
def scanWalk_p43_r79_114 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 114 12 3 81)
def scanWalk_p43_r79_210 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 210 12 3 81)
def scanBoot_p47_r53 (m s : ℕ) : Bool := powers 53 155000000000 m s (bootGen 112095 24 155000000000 8 55)
def scanWalk_p47_r53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 3 55)
def scanWalk_p47_r53_42 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 42 12 3 55)
def scanWalk_p47_r53_84 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 84 12 3 55)
def scanWalk_p47_r53_90 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 90 12 3 55)
def scanWalk_p47_r53_138 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 138 12 3 55)
def scanBoot_p47_r59 (m s : ℕ) : Bool := powers 59 152000000000 m s (bootGen 124785 23 152000000000 8 61)
def scanWalk_p47_r59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 3 61)
def scanWalk_p47_r59_42 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 42 12 3 61)
def scanWalk_p47_r59_90 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 90 12 3 61)
def scanBoot_p47_r61 (m s : ℕ) : Bool := powers 61 155000000000 m s (bootGen 129015 24 155000000000 8 63)
def scanWalk_p47_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanWalk_p47_r61_42 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 42 12 3 63)
def scanBoot_p47_r67 (m s : ℕ) : Bool := powers 67 152000000000 m s (bootGen 141705 23 152000000000 8 69)
def scanWalk_p47_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanWalk_p47_r67_42 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 42 12 3 69)
def scanBoot_p47_r71 (m s : ℕ) : Bool := powers 71 152000000000 m s (bootGen 150165 23 152000000000 8 73)
def scanWalk_p47_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p47_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanWalk_p47_r71_114 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 114 12 3 73)
def scanBoot_p47_r73 (m s : ℕ) : Bool := powers 73 152000000000 m s (bootGen 154395 23 152000000000 8 75)
def scanWalk_p47_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p47_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanWalk_p47_r73_84 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 84 12 3 75)
def scanWalk_p47_r73_114 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 114 12 3 75)
def scanBoot_p47_r79 (m s : ℕ) : Bool := powers 79 152000000000 m s (bootGen 167085 23 152000000000 8 81)
def scanWalk_p47_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p47_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanWalk_p47_r79_90 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 90 12 3 81)
def scanWalk_p47_r79_114 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 114 12 3 81)
def scanWalk_p47_r79_222 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 222 12 3 81)
def scanBoot_p53_r59 (m s : ℕ) : Bool := powers 59 155000000000 m s (bootGen 140715 24 155000000000 8 61)
def scanWalk_p53_r59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 3 61)
def scanWalk_p53_r59_42 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 42 12 3 61)
def scanWalk_p53_r59_90 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 90 12 3 61)
def scanWalk_p53_r59_96 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 96 12 3 61)
def scanWalk_p53_r59_138 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 138 12 3 61)
def scanWalk_p53_r59_150 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 150 12 3 61)
def scanWalk_p53_r59_156 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 156 12 3 61)
def scanBoot_p53_r61 (m s : ℕ) : Bool := powers 61 155000000000 m s (bootGen 145485 24 155000000000 8 63)
def scanWalk_p53_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanWalk_p53_r61_42 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 42 12 3 63)
def scanWalk_p53_r61_96 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 96 12 3 63)
def scanWalk_p53_r61_150 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 150 12 3 63)
def scanWalk_p53_r61_156 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 156 12 3 63)
def scanBoot_p53_r67 (m s : ℕ) : Bool := powers 67 155000000000 m s (bootGen 159795 24 155000000000 8 69)
def scanWalk_p53_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanWalk_p53_r67_42 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 42 12 3 69)
def scanWalk_p53_r67_156 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 156 12 3 69)
def scanBoot_p53_r71 (m s : ℕ) : Bool := powers 71 155000000000 m s (bootGen 169335 24 155000000000 8 73)
def scanWalk_p53_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p53_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanWalk_p53_r71_150 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 150 12 3 73)
def scanWalk_p53_r71_252 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 252 12 3 73)
def scanBoot_p53_r73 (m s : ℕ) : Bool := powers 73 155000000000 m s (bootGen 174105 24 155000000000 8 75)
def scanWalk_p53_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p53_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanWalk_p53_r73_84 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 84 12 3 75)
def scanWalk_p53_r73_120 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 120 12 3 75)
def scanBoot_p53_r79 (m s : ℕ) : Bool := powers 79 152000000000 m s (bootGen 188415 23 152000000000 8 81)
def scanWalk_p53_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p53_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanWalk_p53_r79_90 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 90 12 3 81)
def scanWalk_p53_r79_120 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 120 12 3 81)
def scanBoot_p59_r61 (m s : ℕ) : Bool := powers 61 179000000000 m s (bootGen 161955 32 179000000000 8 63)
def scanWalk_p59_r61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 3 63)
def scanWalk_p59_r61_42 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 42 12 3 63)
def scanWalk_p59_r61_96 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 96 12 3 63)
def scanWalk_p59_r61_102 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 102 12 3 63)
def scanWalk_p59_r61_156 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 156 12 3 63)
def scanWalk_p59_r61_162 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 162 12 3 63)
def scanWalk_p59_r61_456 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 456 12 3 63)
def scanWalk_p59_r61_462 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 462 12 3 63)
def scanBoot_p59_r67 (m s : ℕ) : Bool := powers 67 155000000000 m s (bootGen 177885 24 155000000000 8 69)
def scanWalk_p59_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanWalk_p59_r67_42 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 42 12 3 69)
def scanWalk_p59_r67_102 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 102 12 3 69)
def scanWalk_p59_r67_162 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 162 12 3 69)
def scanWalk_p59_r67_168 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 168 12 3 69)
def scanBoot_p59_r71 (m s : ℕ) : Bool := powers 71 155000000000 m s (bootGen 188505 24 155000000000 8 73)
def scanWalk_p59_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p59_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanWalk_p59_r71_102 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 102 12 3 73)
def scanWalk_p59_r71_156 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 156 12 3 73)
def scanWalk_p59_r71_168 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 168 12 3 73)
def scanWalk_p59_r71_174 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 174 12 3 73)
def scanBoot_p59_r73 (m s : ℕ) : Bool := powers 73 152000000000 m s (bootGen 193815 23 152000000000 8 75)
def scanWalk_p59_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p59_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanWalk_p59_r73_168 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 168 12 3 75)
def scanWalk_p59_r73_174 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 174 12 3 75)
def scanWalk_p59_r73_216 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 216 12 3 75)
def scanBoot_p59_r79 (m s : ℕ) : Bool := powers 79 155000000000 m s (bootGen 209745 24 155000000000 8 81)
def scanWalk_p59_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p59_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanWalk_p59_r79_90 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 90 12 3 81)
def scanWalk_p59_r79_126 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 126 12 3 81)
def scanWalk_p59_r79_174 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 174 12 3 81)
def scanBoot_p61_r67 (m s : ℕ) : Bool := powers 67 174000000000 m s (bootGen 183915 30 174000000000 8 69)
def scanWalk_p61_r67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 3 69)
def scanWalk_p61_r67_42 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 42 12 3 69)
def scanWalk_p61_r67_102 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 102 12 3 69)
def scanWalk_p61_r67_108 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 108 12 3 69)
def scanWalk_p61_r67_150 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 150 12 3 69)
def scanWalk_p61_r67_162 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 162 12 3 69)
def scanWalk_p61_r67_168 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 168 12 3 69)
def scanWalk_p61_r67_180 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 180 12 3 69)
def scanBoot_p61_r71 (m s : ℕ) : Bool := powers 71 155000000000 m s (bootGen 194895 24 155000000000 8 73)
def scanWalk_p61_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p61_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanWalk_p61_r71_102 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 102 12 3 73)
def scanWalk_p61_r71_108 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 108 12 3 73)
def scanWalk_p61_r71_168 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 168 12 3 73)
def scanWalk_p61_r71_174 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 174 12 3 73)
def scanBoot_p61_r73 (m s : ℕ) : Bool := powers 73 165000000000 m s (bootGen 200385 27 165000000000 8 75)
def scanWalk_p61_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p61_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanWalk_p61_r73_108 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 108 12 3 75)
def scanWalk_p61_r73_156 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 156 12 3 75)
def scanWalk_p61_r73_168 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 168 12 3 75)
def scanWalk_p61_r73_174 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 174 12 3 75)
def scanBoot_p61_r79 (m s : ℕ) : Bool := powers 79 155000000000 m s (bootGen 216855 24 155000000000 8 81)
def scanWalk_p61_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p61_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanWalk_p61_r79_162 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 162 12 3 81)
def scanWalk_p61_r79_174 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 174 12 3 81)
def scanWalk_p61_r79_180 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 180 12 3 81)
def scanWalk_p61_r79_222 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 222 12 3 81)
def scanBoot_p67_r71 (m s : ℕ) : Bool := powers 71 165000000000 m s (bootGen 214065 27 165000000000 8 73)
def scanWalk_p67_r71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 3 73)
def scanWalk_p67_r71_42 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 42 12 3 73)
def scanWalk_p67_r71_102 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 102 12 3 73)
def scanWalk_p67_r71_108 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 108 12 3 73)
def scanWalk_p67_r71_114 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 114 12 3 73)
def scanWalk_p67_r71_174 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 174 12 3 73)
def scanWalk_p67_r71_180 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 180 12 3 73)
def scanWalk_p67_r71_306 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 306 12 3 73)
def scanWalk_p67_r71_324 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 324 12 3 73)
def scanBoot_p67_r73 (m s : ℕ) : Bool := powers 73 174000000000 m s (bootGen 220095 30 174000000000 8 75)
def scanWalk_p67_r73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 3 75)
def scanWalk_p67_r73_42 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 42 12 3 75)
def scanWalk_p67_r73_108 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 108 12 3 75)
def scanWalk_p67_r73_114 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 114 12 3 75)
def scanWalk_p67_r73_162 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 162 12 3 75)
def scanWalk_p67_r73_174 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 174 12 3 75)
def scanWalk_p67_r73_180 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 180 12 3 75)
def scanWalk_p67_r73_192 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 192 12 3 75)
def scanBoot_p67_r79 (m s : ℕ) : Bool := powers 79 155000000000 m s (bootGen 238185 24 155000000000 8 81)
def scanWalk_p67_r79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 3 81)
def scanWalk_p67_r79_42 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 42 12 3 81)
def scanWalk_p67_r79_114 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 114 12 3 81)
def scanWalk_p67_r79_168 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 168 12 3 81)
def scanWalk_p67_r79_180 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 180 12 3 81)
def scanWalk_p67_r79_186 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 186 12 3 81)
def scanWalk_p67_r79_198 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 198 12 3 81)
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

private def gaps_p29_r31 : List ℕ := [2, 7, 11, 22, 26, 67, 71]
private def seed_p29_r31_pl : PLift (seedCheck32 gaps_p29_r31 40455 71 246 34353 93 [1, 3, 5, 9, 15, 29, 31, 45, 87, 93] [145, 155, 261, 279, 435, 465, 899, 1305, 1395, 2697, 4495, 8091, 13485] [29, 31]) := ⟨by decide +kernel⟩
private def norun_p29_r31_pl : PLift (noRun gaps_p29_r31 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r37 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 113, 118]
private def seed_p29_r37_pl : PLift (seedCheck32 gaps_p29_r37 48285 118 368 40516 145 [1, 3, 5, 9, 15, 29, 37, 45, 87, 111, 145] [185, 261, 333, 435, 555, 1073, 1305, 1665, 3219, 5365, 9657, 16095] [29, 37]) := ⟨by decide +kernel⟩
private def norun_p29_r37_pl : PLift (noRun gaps_p29_r37 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r41 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67, 81]
private def seed_p29_r41_pl : PLift (seedCheck32 gaps_p29_r41 53505 81 421 44693 145 [1, 3, 5, 9, 15, 29, 41, 45, 87, 123, 145] [205, 261, 369, 435, 615, 1189, 1305, 1845, 3567, 5945, 10701, 17835] [29, 41]) := ⟨by decide +kernel⟩
private def norun_p29_r41_pl : PLift (noRun gaps_p29_r41 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r43 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40]
private def seed_p29_r43_pl : PLift (seedCheck32 gaps_p29_r43 56115 40 196 46804 87 [1, 3, 5, 9, 15, 29, 43, 45, 87] [129, 145, 215, 261, 387, 435, 645, 1247, 1305, 1935, 3741, 6235, 11223, 18705] [29, 43]) := ⟨by decide +kernel⟩
private def norun_p29_r43_pl : PLift (noRun gaps_p29_r43 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r47 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 118, 123]
private def seed_p29_r47_pl : PLift (seedCheck32 gaps_p29_r47 61335 123 403 50861 145 [1, 3, 5, 9, 15, 29, 45, 47, 87, 141, 145] [235, 261, 423, 435, 705, 1305, 1363, 2115, 4089, 6815, 12267, 20445] [29, 47]) := ⟨by decide +kernel⟩
private def norun_p29_r47_pl : PLift (noRun gaps_p29_r47 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r53 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40]
private def seed_p29_r53_pl : PLift (seedCheck32 gaps_p29_r53 69165 40 206 57154 87 [1, 3, 5, 9, 15, 29, 45, 53, 87] [145, 159, 261, 265, 435, 477, 795, 1305, 1537, 2385, 4611, 7685, 13833, 23055] [29, 53]) := ⟨by decide +kernel⟩
private def norun_p29_r53_pl : PLift (noRun gaps_p29_r53 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r59 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 81, 85]
private def seed_p29_r59_pl : PLift (seedCheck32 gaps_p29_r59 76995 85 312 63319 145 [1, 3, 5, 9, 15, 29, 45, 59, 87, 145] [177, 261, 295, 435, 531, 885, 1305, 1711, 2655, 5133, 8555, 15399, 25665] [29, 59]) := ⟨by decide +kernel⟩
private def norun_p29_r59_pl : PLift (noRun gaps_p29_r59 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40]
private def seed_p29_r61_pl : PLift (seedCheck32 gaps_p29_r61 79605 40 127 65434 61 [1, 3, 5, 9, 15, 29, 45, 61] [87, 145, 183, 261, 305, 435, 549, 915, 1305, 1769, 2745, 5307, 8845, 15921, 26535] [29, 61]) := ⟨by decide +kernel⟩
private def norun_p29_r61_pl : PLift (noRun gaps_p29_r61 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40]
private def seed_p29_r67_pl : PLift (seedCheck32 gaps_p29_r67 87435 40 133 71644 67 [1, 3, 5, 9, 15, 29, 45, 67] [87, 145, 201, 261, 335, 435, 603, 1005, 1305, 1943, 3015, 5829, 9715, 17487, 29145] [29, 67]) := ⟨by decide +kernel⟩
private def norun_p29_r67_pl : PLift (noRun gaps_p29_r67 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67]
private def seed_p29_r71_pl : PLift (seedCheck32 gaps_p29_r71 92655 67 342 75757 145 [1, 3, 5, 9, 15, 29, 45, 71, 87, 145] [213, 261, 355, 435, 639, 1065, 1305, 2059, 3195, 6177, 10295, 18531, 30885] [29, 71]) := ⟨by decide +kernel⟩
private def norun_p29_r71_pl : PLift (noRun gaps_p29_r71 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67, 71, 109, 113]
private def seed_p29_r73_pl : PLift (seedCheck32 gaps_p29_r73 95265 113 517 77781 219 [1, 3, 5, 9, 15, 29, 45, 73, 87, 145, 219] [261, 365, 435, 657, 1095, 1305, 2117, 3285, 6351, 10585, 19053, 31755] [29, 73]) := ⟨by decide +kernel⟩
private def norun_p29_r73_pl : PLift (noRun gaps_p29_r73 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67, 71, 76, 81]
private def seed_p29_r79_pl : PLift (seedCheck32 gaps_p29_r79 103095 81 336 84023 145 [1, 3, 5, 9, 15, 29, 45, 79, 87, 145] [237, 261, 395, 435, 711, 1185, 1305, 2291, 3555, 6873, 11455, 20619, 34365] [29, 79]) := ⟨by decide +kernel⟩
private def norun_p29_r79_pl : PLift (noRun gaps_p29_r79 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r83 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67, 71, 76, 81, 85, 109, 123]
private def seed_p29_r83_pl : PLift (seedCheck32 gaps_p29_r83 108315 123 547 88121 249 [1, 3, 5, 9, 15, 29, 45, 83, 87, 145, 249] [261, 415, 435, 747, 1245, 1305, 2407, 3735, 7221, 12035, 21663, 36105] [29, 83]) := ⟨by decide +kernel⟩
private def norun_p29_r83_pl : PLift (noRun gaps_p29_r83 1 = true) := ⟨by decide +kernel⟩
private def gaps_p29_r89 : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67, 71, 76, 81, 85, 212, 216]
private def seed_p29_r89_pl : PLift (seedCheck32 gaps_p29_r89 116145 216 739 94238 267 [1, 3, 5, 9, 15, 29, 45, 87, 89, 145, 261, 267] [435, 445, 801, 1305, 1335, 2581, 4005, 7743, 12905, 23229, 38715] [29, 89]) := ⟨by decide +kernel⟩
private def norun_p29_r89_pl : PLift (noRun gaps_p29_r89 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r37 : List ℕ := [2, 7, 11, 22, 26]
private def seed_p31_r37_pl : PLift (seedCheck32 gaps_p31_r37 51615 26 74 43206 37 [1, 3, 5, 9, 15, 31, 37] [45, 93, 111, 155, 185, 279, 333, 465, 555, 1147, 1395, 1665, 3441, 5735, 10323, 17205] [31, 37]) := ⟨by decide +kernel⟩
private def norun_p31_r37_pl : PLift (noRun gaps_p31_r37 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r41 : List ℕ := [2, 7, 11, 22, 26, 38, 67, 83]
private def seed_p31_r41_pl : PLift (seedCheck32 gaps_p31_r41 57195 83 282 47553 123 [1, 3, 5, 9, 15, 31, 41, 45, 93, 123] [155, 205, 279, 369, 465, 615, 1271, 1395, 1845, 3813, 6355, 11439, 19065] [31, 41]) := ⟨by decide +kernel⟩
private def norun_p31_r41_pl : PLift (noRun gaps_p31_r41 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r43 : List ℕ := [2, 7, 11, 22, 26, 38, 42]
private def seed_p31_r43_pl : PLift (seedCheck32 gaps_p31_r43 59985 42 202 49796 93 [1, 3, 5, 9, 15, 31, 43, 45, 93] [129, 155, 215, 279, 387, 465, 645, 1333, 1395, 1935, 3999, 6665, 11997, 19995] [31, 43]) := ⟨by decide +kernel⟩
private def norun_p31_r43_pl : PLift (noRun gaps_p31_r43 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r47 : List ℕ := [2, 7, 11, 22, 26, 38, 42]
private def seed_p31_r47_pl : PLift (seedCheck32 gaps_p31_r47 65565 42 206 54200 93 [1, 3, 5, 9, 15, 31, 45, 47, 93] [141, 155, 235, 279, 423, 465, 705, 1395, 1457, 2115, 4371, 7285, 13113, 21855] [31, 47]) := ⟨by decide +kernel⟩
private def norun_p31_r47_pl : PLift (noRun gaps_p31_r47 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r53 : List ℕ := [2, 7, 11, 22, 26, 38, 42]
private def seed_p31_r53_pl : PLift (seedCheck32 gaps_p31_r53 73935 42 212 60806 93 [1, 3, 5, 9, 15, 31, 45, 53, 93] [155, 159, 265, 279, 465, 477, 795, 1395, 1643, 2385, 4929, 8215, 14787, 24645] [31, 53]) := ⟨by decide +kernel⟩
private def norun_p31_r53_pl : PLift (noRun gaps_p31_r53 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r59 : List ℕ := [2, 7, 11, 22, 26, 38, 42]
private def seed_p31_r59_pl : PLift (seedCheck32 gaps_p31_r59 82305 42 218 67412 93 [1, 3, 5, 9, 15, 31, 45, 59, 93] [155, 177, 279, 295, 465, 531, 885, 1395, 1829, 2655, 5487, 9145, 16461, 27435] [31, 59]) := ⟨by decide +kernel⟩
private def norun_p31_r59_pl : PLift (noRun gaps_p31_r59 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r61 : List ℕ := [2, 7, 11, 22, 26, 38, 42, 83, 87]
private def seed_p31_r61_pl : PLift (seedCheck32 gaps_p31_r61 85095 87 330 69569 155 [1, 3, 5, 9, 15, 31, 45, 61, 93, 155] [183, 279, 305, 465, 549, 915, 1395, 1891, 2745, 5673, 9455, 17019, 28365] [31, 61]) := ⟨by decide +kernel⟩
private def norun_p31_r61_pl : PLift (noRun gaps_p31_r61 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r67 : List ℕ := [2, 7, 11, 22, 26, 38, 42]
private def seed_p31_r67_pl : PLift (seedCheck32 gaps_p31_r67 93465 42 226 76220 93 [1, 3, 5, 9, 15, 31, 45, 67, 93] [155, 201, 279, 335, 465, 603, 1005, 1395, 2077, 3015, 6231, 10385, 18693, 31155] [31, 67]) := ⟨by decide +kernel⟩
private def norun_p31_r67_pl : PLift (noRun gaps_p31_r67 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r71 : List ℕ := [2, 7, 11, 22, 26, 38, 42, 67]
private def seed_p31_r71_pl : PLift (seedCheck32 gaps_p31_r71 99045 67 360 80599 155 [1, 3, 5, 9, 15, 31, 45, 71, 93, 155] [213, 279, 355, 465, 639, 1065, 1395, 2201, 3195, 6603, 11005, 19809, 33015] [31, 71]) := ⟨by decide +kernel⟩
private def norun_p31_r71_pl : PLift (noRun gaps_p31_r71 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r73 : List ℕ := [2, 7, 11, 22, 26, 38, 42, 67, 71, 115]
private def seed_p31_r73_pl : PLift (seedCheck32 gaps_p31_r73 101835 115 533 82753 219 [1, 3, 5, 9, 15, 31, 45, 73, 93, 155, 219] [279, 365, 465, 657, 1095, 1395, 2263, 3285, 6789, 11315, 20367, 33945] [31, 73]) := ⟨by decide +kernel⟩
private def norun_p31_r73_pl : PLift (noRun gaps_p31_r73 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r79 : List ℕ := [2, 7, 11, 22, 26, 38, 42, 67, 71]
private def seed_p31_r79_pl : PLift (seedCheck32 gaps_p31_r79 110205 71 364 89403 155 [1, 3, 5, 9, 15, 31, 45, 79, 93, 155] [237, 279, 395, 465, 711, 1185, 1395, 2449, 3555, 7347, 12245, 22041, 36735] [31, 79]) := ⟨by decide +kernel⟩
private def norun_p31_r79_pl : PLift (noRun gaps_p31_r79 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r83 : List ℕ := [2, 7, 11, 22, 26, 38, 42, 67, 71]
private def seed_p31_r83_pl : PLift (seedCheck32 gaps_p31_r83 115785 71 368 93807 155 [1, 3, 5, 9, 15, 31, 45, 83, 93, 155] [249, 279, 415, 465, 747, 1245, 1395, 2573, 3735, 7719, 12865, 23157, 38595] [31, 83]) := ⟨by decide +kernel⟩
private def norun_p31_r83_pl : PLift (noRun gaps_p31_r83 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31_r89 : List ℕ := [2, 7, 11, 22, 26, 38, 42, 67, 71, 83, 87, 115, 131]
private def seed_p31_r89_pl : PLift (seedCheck32 gaps_p31_r89 124155 131 581 100353 267 [1, 3, 5, 9, 15, 31, 45, 89, 93, 155, 267] [279, 445, 465, 801, 1335, 1395, 2759, 4005, 8277, 13795, 24831, 41385] [31, 89]) := ⟨by decide +kernel⟩
private def norun_p31_r89_pl : PLift (noRun gaps_p31_r89 1 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r41 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 76, 80, 122, 145]
private def seed_p37_r41_pl : PLift (seedCheck32 gaps_p37_r41 68265 145 429 56077 185 [1, 3, 5, 9, 15, 37, 41, 45, 111, 123, 185] [205, 333, 369, 555, 615, 1517, 1665, 1845, 4551, 7585, 13653, 22755] [37, 41]) := ⟨by decide +kernel⟩
private def norun_p37_r41_pl : PLift (noRun gaps_p37_r41 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r43 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 79, 122]
private def seed_p37_r43_pl : PLift (seedCheck32 gaps_p37_r43 71595 122 460 58698 185 [1, 3, 5, 9, 15, 37, 43, 45, 111, 129, 185] [215, 333, 387, 555, 645, 1591, 1665, 1935, 4773, 7955, 14319, 23865] [37, 43]) := ⟨by decide +kernel⟩
private def norun_p37_r43_pl : PLift (noRun gaps_p37_r43 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r47 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 81, 118]
private def seed_p37_r47_pl : PLift (seedCheck32 gaps_p37_r47 78255 118 480 63898 185 [1, 3, 5, 9, 15, 37, 45, 47, 111, 141, 185] [235, 333, 423, 555, 705, 1665, 1739, 2115, 5217, 8695, 15651, 26085] [37, 47]) := ⟨by decide +kernel⟩
private def norun_p37_r47_pl : PLift (noRun gaps_p37_r47 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r53 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 79, 84, 89, 133, 137, 142, 146]
private def seed_p37_r53_pl : PLift (seedCheck32 gaps_p37_r53 88245 146 476 71664 185 [1, 3, 5, 9, 15, 37, 45, 53, 111, 159, 185] [265, 333, 477, 555, 795, 1665, 1961, 2385, 5883, 9805, 17649, 29415] [37, 53]) := ⟨by decide +kernel⟩
private def norun_p37_r53_pl : PLift (noRun gaps_p37_r53 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r59 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 81, 93]
private def seed_p37_r59_pl : PLift (seedCheck32 gaps_p37_r59 98235 93 368 79511 177 [1, 3, 5, 9, 15, 37, 45, 59, 111, 177] [185, 295, 333, 531, 555, 885, 1665, 2183, 2655, 6549, 10915, 19647, 32745] [37, 59]) := ⟨by decide +kernel⟩
private def norun_p37_r59_pl : PLift (noRun gaps_p37_r59 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 137, 142, 145, 150]
private def seed_p37_r61_pl : PLift (seedCheck32 gaps_p37_r61 101565 150 504 82052 185 [1, 3, 5, 9, 15, 37, 45, 61, 111, 183, 185] [305, 333, 549, 555, 915, 1665, 2257, 2745, 6771, 11285, 20313, 33855] [37, 61]) := ⟨by decide +kernel⟩
private def norun_p37_r61_pl : PLift (noRun gaps_p37_r61 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 89, 93, 146, 147]
private def seed_p37_r67_pl : PLift (seedCheck32 gaps_p37_r67 111555 147 531 89849 201 [1, 3, 5, 9, 15, 37, 45, 67, 111, 185, 201] [333, 335, 555, 603, 1005, 1665, 2479, 3015, 7437, 12395, 22311, 37185] [37, 67]) := ⟨by decide +kernel⟩
private def norun_p37_r67_pl : PLift (noRun gaps_p37_r67 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 93, 142, 147, 150, 155]
private def seed_p37_r71_pl : PLift (seedCheck32 gaps_p37_r71 118215 155 539 95037 213 [1, 3, 5, 9, 15, 37, 45, 71, 111, 185, 213] [333, 355, 555, 639, 1065, 1665, 2627, 3195, 7881, 13135, 23643, 39405] [37, 71]) := ⟨by decide +kernel⟩
private def norun_p37_r71_pl : PLift (noRun gaps_p37_r71 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 71, 80, 84, 104, 108]
private def seed_p37_r73_pl : PLift (seedCheck32 gaps_p37_r73 121545 108 594 97682 219 [1, 3, 5, 9, 15, 37, 45, 73, 111, 185, 219] [333, 365, 555, 657, 1095, 1665, 2701, 3285, 8103, 13505, 24309, 40515] [37, 73]) := ⟨by decide +kernel⟩
private def norun_p37_r73_pl : PLift (noRun gaps_p37_r73 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 71, 76, 81, 113, 118, 150, 155, 187, 192, 224, 229]
private def seed_p37_r79_pl : PLift (seedCheck32 gaps_p37_r79 131535 229 830 105355 333 [1, 3, 5, 9, 15, 37, 45, 79, 111, 185, 237, 333] [395, 555, 711, 1185, 1665, 2923, 3555, 8769, 14615, 26307, 43845] [37, 79]) := ⟨by decide +kernel⟩
private def norun_p37_r79_pl : PLift (noRun gaps_p37_r79 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r83 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 71, 76, 79, 80, 81, 118, 122, 187, 229]
private def seed_p37_r83_pl : PLift (seedCheck32 gaps_p37_r83 138195 229 846 110551 333 [1, 3, 5, 9, 15, 37, 45, 83, 111, 185, 249, 333] [415, 555, 747, 1245, 1665, 3071, 3735, 9213, 15355, 27639, 46065] [37, 83]) := ⟨by decide +kernel⟩
private def norun_p37_r83_pl : PLift (noRun gaps_p37_r83 3 = true) := ⟨by decide +kernel⟩
private def gaps_p37_r89 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 39, 44, 71, 76, 79, 80, 81, 84, 133, 182]
private def seed_p37_r89_pl : PLift (seedCheck32 gaps_p37_r89 148185 182 584 118392 267 [1, 3, 5, 9, 15, 37, 45, 89, 111, 185, 267] [333, 445, 555, 801, 1335, 1665, 3293, 4005, 9879, 16465, 29637, 49395] [37, 89]) := ⟨by decide +kernel⟩
private def norun_p37_r89_pl : PLift (noRun gaps_p37_r89 3 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r43 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 79, 80, 81, 82, 83, 122, 125, 160, 163]
private def seed_p41_r43_pl : PLift (seedCheck32 gaps_p41_r43 79335 163 455 64645 205 [1, 3, 5, 9, 15, 41, 43, 45, 123, 129, 205] [215, 369, 387, 615, 645, 1763, 1845, 1935, 5289, 8815, 15867, 26445] [41, 43]) := ⟨by decide +kernel⟩
private def norun_p41_r43_pl : PLift (noRun gaps_p41_r43 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r47 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 81, 82, 83, 84, 85, 130]
private def seed_p41_r47_pl : PLift (seedCheck32 gaps_p41_r47 86715 130 504 70402 205 [1, 3, 5, 9, 15, 41, 45, 47, 123, 141, 205] [235, 369, 423, 615, 705, 1845, 1927, 2115, 5781, 9635, 17343, 28905] [41, 47]) := ⟨by decide +kernel⟩
private def norun_p41_r47_pl : PLift (noRun gaps_p41_r47 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r53 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 79, 84, 88, 93, 120, 134, 161, 202, 243]
private def seed_p41_r53_pl : PLift (seedCheck32 gaps_p41_r53 97785 243 680 78875 265 [1, 3, 5, 9, 15, 41, 45, 53, 123, 159, 205, 265] [369, 477, 615, 795, 1845, 2173, 2385, 6519, 10865, 19557, 32595] [41, 53]) := ⟨by decide +kernel⟩
private def norun_p41_r53_pl : PLift (noRun gaps_p41_r53 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r59 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 81, 85, 93, 97, 216]
private def seed_p41_r59_pl : PLift (seedCheck32 gaps_p41_r59 108855 216 761 87488 295 [1, 3, 5, 9, 15, 41, 45, 59, 123, 177, 205, 295] [369, 531, 615, 885, 1845, 2419, 2655, 7257, 12095, 21771, 36285] [41, 59]) := ⟨by decide +kernel⟩
private def norun_p41_r59_pl : PLift (noRun gaps_p41_r59 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 83, 97, 145, 149, 154, 158]
private def seed_p41_r61_pl : PLift (seedCheck32 gaps_p41_r61 112545 158 532 90408 205 [1, 3, 5, 9, 15, 41, 45, 61, 123, 183, 205] [305, 369, 549, 615, 915, 1845, 2501, 2745, 7503, 12505, 22509, 37515] [41, 61]) := ⟨by decide +kernel⟩
private def norun_p41_r61_pl : PLift (noRun gaps_p41_r61 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 93, 134, 149, 160, 175]
private def seed_p41_r67_pl : PLift (seedCheck32 gaps_p41_r67 123615 175 539 98977 205 [1, 3, 5, 9, 15, 41, 45, 67, 123, 201, 205] [335, 369, 603, 615, 1005, 1845, 2747, 3015, 8241, 13735, 24723, 41205] [41, 67]) := ⟨by decide +kernel⟩
private def norun_p41_r67_pl : PLift (noRun gaps_p41_r67 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 67, 82, 93, 97, 108, 154, 159]
private def seed_p41_r71_pl : PLift (seedCheck32 gaps_p41_r71 130995 159 571 104717 213 [1, 3, 5, 9, 15, 41, 45, 71, 123, 205, 213] [355, 369, 615, 639, 1065, 1845, 2911, 3195, 8733, 14555, 26199, 43665] [41, 71]) := ⟨by decide +kernel⟩
private def norun_p41_r71_pl : PLift (noRun gaps_p41_r71 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 67, 80, 84, 108, 112, 125, 149, 154, 157, 158, 161, 166, 190, 203, 207]
private def seed_p41_r73_pl : PLift (seedCheck32 gaps_p41_r73 134685 207 896 107531 365 [1, 3, 5, 9, 15, 41, 45, 73, 123, 205, 219, 365] [369, 615, 657, 1095, 1845, 2993, 3285, 8979, 14965, 26937, 44895] [41, 73]) := ⟨by decide +kernel⟩
private def norun_p41_r73_pl : PLift (noRun gaps_p41_r73 7 = true) := ⟨by decide +kernel⟩
private def gaps_p41_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 43, 52, 67, 76, 81, 117, 122, 158, 159, 160, 161, 162, 163, 199, 204]
private def seed_p41_r79_pl : PLift (seedCheck32 gaps_p41_r79 145755 204 927 116120 369 [1, 3, 5, 9, 15, 41, 45, 79, 123, 205, 237, 369] [395, 615, 711, 1185, 1845, 3239, 3555, 9717, 16195, 29151, 48585] [41, 79]) := ⟨by decide +kernel⟩
private def norun_p41_r79_pl : PLift (noRun gaps_p41_r79 7 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r47 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 81, 82, 83, 84, 85, 86, 87, 126, 127, 128, 131]
private def seed_p43_r47_pl : PLift (seedCheck32 gaps_p43_r47 90945 131 521 73659 215 [1, 3, 5, 9, 15, 43, 45, 47, 129, 141, 215] [235, 387, 423, 645, 705, 1935, 2021, 2115, 6063, 10105, 18189, 30315] [43, 47]) := ⟨by decide +kernel⟩
private def norun_p43_r47_pl : PLift (noRun gaps_p43_r47 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r53 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 79, 84, 87, 90, 95, 136, 140]
private def seed_p43_r53_pl : PLift (seedCheck32 gaps_p43_r53 102555 140 536 82632 215 [1, 3, 5, 9, 15, 43, 45, 53, 129, 159, 215] [265, 387, 477, 645, 795, 1935, 2279, 2385, 6837, 11395, 20511, 34185] [43, 53]) := ⟨by decide +kernel⟩
private def norun_p43_r53_pl : PLift (noRun gaps_p43_r53 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r59 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 81, 85, 90, 95, 99, 140, 169, 214]
private def seed_p43_r59_pl : PLift (seedCheck32 gaps_p43_r59 114165 214 781 91540 295 [1, 3, 5, 9, 15, 43, 45, 59, 129, 177, 215, 295] [387, 531, 645, 885, 1935, 2537, 2655, 7611, 12685, 22833, 38055] [43, 59]) := ⟨by decide +kernel⟩
private def norun_p43_r59_pl : PLift (noRun gaps_p43_r59 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 83, 87, 95, 99, 140, 151, 160, 171]
private def seed_p43_r61_pl : PLift (seedCheck32 gaps_p43_r61 118035 171 537 94577 215 [1, 3, 5, 9, 15, 43, 45, 61, 129, 183, 215] [305, 387, 549, 645, 915, 1935, 2623, 2745, 7869, 13115, 23607, 39345] [43, 61]) := ⟨by decide +kernel⟩
private def norun_p43_r61_pl : PLift (noRun gaps_p43_r61 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 151, 166]
private def seed_p43_r67_pl : PLift (seedCheck32 gaps_p43_r67 129645 166 566 103564 215 [1, 3, 5, 9, 15, 43, 45, 67, 129, 201, 215] [335, 387, 603, 645, 1005, 1935, 2881, 3015, 8643, 14405, 25929, 43215] [43, 67]) := ⟨by decide +kernel⟩
private def norun_p43_r67_pl : PLift (noRun gaps_p43_r67 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 82, 110, 151, 155, 166, 170, 211]
private def seed_p43_r71_pl : PLift (seedCheck32 gaps_p43_r71 137385 211 892 109507 355 [1, 3, 5, 9, 15, 43, 45, 71, 129, 213, 215, 355] [387, 639, 645, 1065, 1935, 3053, 3195, 9159, 15265, 27477, 45795] [43, 71]) := ⟨by decide +kernel⟩
private def norun_p43_r71_pl : PLift (noRun gaps_p43_r71 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 80, 84, 95, 99, 110, 114, 155, 160, 163, 168, 209, 213, 329]
private def seed_p43_r73_pl : PLift (seedCheck32 gaps_p43_r73 141255 329 792 112383 365 [1, 3, 5, 9, 15, 43, 45, 73, 129, 215, 219, 365] [387, 645, 657, 1095, 1935, 3139, 3285, 9417, 15695, 28251, 47085] [43, 73]) := ⟨by decide +kernel⟩
private def norun_p43_r73_pl : PLift (noRun gaps_p43_r73 9 = true) := ⟨by decide +kernel⟩
private def gaps_p43_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 81, 86, 90, 110, 114, 119, 160, 163, 164, 165, 166, 169, 210]
private def seed_p43_r79_pl : PLift (seedCheck32 gaps_p43_r79 152865 210 957 121484 387 [1, 3, 5, 9, 15, 43, 45, 79, 129, 215, 237, 387] [395, 645, 711, 1185, 1935, 3397, 3555, 10191, 16985, 30573, 50955] [43, 79]) := ⟨by decide +kernel⟩
private def norun_p43_r79_pl : PLift (noRun gaps_p43_r79 9 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r53 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 84, 87, 88, 89, 90, 91, 94, 134, 135, 136, 137, 138, 139, 140, 143, 152, 181, 185]
private def seed_p47_r53_pl : PLift (seedCheck32 gaps_p47_r53 112095 185 792 89895 265 [1, 3, 5, 9, 15, 45, 47, 53, 141, 159, 235, 265] [423, 477, 705, 795, 2115, 2385, 2491, 7473, 12455, 22419, 37365] [47, 53]) := ⟨by decide +kernel⟩
private def norun_p47_r53_pl : PLift (noRun gaps_p47_r53 11 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r59 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 81, 85, 90, 94, 99, 103, 140, 143, 148]
private def seed_p47_r59_pl : PLift (seedCheck32 gaps_p47_r59 124785 148 588 99706 235 [1, 3, 5, 9, 15, 45, 47, 59, 141, 177, 235] [295, 423, 531, 705, 885, 2115, 2655, 2773, 8319, 13865, 24957, 41595] [47, 59]) := ⟨by decide +kernel⟩
private def norun_p47_r59_pl : PLift (noRun gaps_p47_r59 11 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 83, 87, 99, 103, 143, 148, 152, 175, 179, 224]
private def seed_p47_r61_pl : PLift (seedCheck32 gaps_p47_r61 129015 224 825 102888 305 [1, 3, 5, 9, 15, 45, 47, 61, 141, 183, 235, 305] [423, 549, 705, 915, 2115, 2745, 2867, 8601, 14335, 25803, 43005] [47, 61]) := ⟨by decide +kernel⟩
private def norun_p47_r61_pl : PLift (noRun gaps_p47_r61 11 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 89, 103, 148, 152, 181, 185]
private def seed_p47_r67_pl : PLift (seedCheck32 gaps_p47_r67 141705 185 583 112701 235 [1, 3, 5, 9, 15, 45, 47, 67, 141, 201, 235] [335, 423, 603, 705, 1005, 2115, 3015, 3149, 9447, 15745, 28341, 47235] [47, 67]) := ⟨by decide +kernel⟩
private def norun_p47_r67_pl : PLift (noRun gaps_p47_r67 11 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 82, 114, 152, 185]
private def seed_p47_r71_pl : PLift (seedCheck32 gaps_p47_r71 150165 185 599 119217 235 [1, 3, 5, 9, 15, 45, 47, 71, 141, 213, 235] [355, 423, 639, 705, 1065, 2115, 3195, 3337, 10011, 16685, 30033, 50055] [47, 71]) := ⟨by decide +kernel⟩
private def norun_p47_r71_pl : PLift (noRun gaps_p47_r71 11 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 84, 99, 114, 163, 167, 172, 176]
private def seed_p47_r73_pl : PLift (seedCheck32 gaps_p47_r73 154395 176 616 122484 235 [1, 3, 5, 9, 15, 45, 47, 73, 141, 219, 235] [365, 423, 657, 705, 1095, 2115, 3285, 3431, 10293, 17155, 30879, 51465] [47, 73]) := ⟨by decide +kernel⟩
private def norun_p47_r73_pl : PLift (noRun gaps_p47_r73 11 = true) := ⟨by decide +kernel⟩
private def gaps_p47_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 81, 86, 90, 114, 118, 123, 163, 167, 178, 182, 222, 227, 231]
private def seed_p47_r79_pl : PLift (seedCheck32 gaps_p47_r79 167085 231 980 132203 395 [1, 3, 5, 9, 15, 45, 47, 79, 141, 235, 237, 395] [423, 705, 711, 1185, 2115, 3555, 3713, 11139, 18565, 33417, 55695] [47, 79]) := ⟨by decide +kernel⟩
private def norun_p47_r79_pl : PLift (noRun gaps_p47_r79 11 = true) := ⟨by decide +kernel⟩
private def gaps_p53_r59 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 90, 93, 94, 95, 96, 97, 100, 138, 143, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 199, 203, 211]
private def seed_p53_r59_pl : PLift (seedCheck32 gaps_p53_r59 140715 211 579 111793 265 [1, 3, 5, 9, 15, 45, 53, 59, 159, 177, 265] [295, 477, 531, 795, 885, 2385, 2655, 3127, 9381, 15635, 28143, 46905] [53, 59]) := ⟨by decide +kernel⟩
private def norun_p53_r59_pl : PLift (noRun gaps_p53_r59 11 = true) := ⟨by decide +kernel⟩
private def gaps_p53_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 87, 92, 95, 96, 97, 100, 105, 140, 145, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 161, 166, 170, 181, 185, 190, 194]
private def seed_p53_r61_pl : PLift (seedCheck32 gaps_p53_r61 145485 194 604 115464 265 [1, 3, 5, 9, 15, 45, 53, 61, 159, 183, 265] [305, 477, 549, 795, 915, 2385, 2745, 3233, 9699, 16165, 29097, 48495] [53, 61]) := ⟨by decide +kernel⟩
private def norun_p53_r61_pl : PLift (noRun gaps_p53_r61 11 = true) := ⟨by decide +kernel⟩
private def gaps_p53_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 89, 93, 105, 109, 146, 151, 154, 155, 156, 157, 158, 161, 196, 199, 200, 203, 248]
private def seed_p53_r67_pl : PLift (seedCheck32 gaps_p53_r67 159795 248 909 126372 335 [1, 3, 5, 9, 15, 45, 53, 67, 159, 201, 265, 335] [477, 603, 795, 1005, 2385, 3015, 3551, 10653, 17755, 31959, 53265] [53, 67]) := ⟨by decide +kernel⟩
private def norun_p53_r67_pl : PLift (noRun gaps_p53_r67 11 = true) := ⟨by decide +kernel⟩
private def gaps_p53_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 93, 97, 105, 109, 150, 155, 158, 161, 166, 195, 200, 203, 206, 211, 252, 256]
private def seed_p53_r71_pl : PLift (seedCheck32 gaps_p53_r71 169335 256 937 133672 355 [1, 3, 5, 9, 15, 45, 53, 71, 159, 213, 265, 355] [477, 639, 795, 1065, 2385, 3195, 3763, 11289, 18815, 33867, 56445] [53, 71]) := ⟨by decide +kernel⟩
private def norun_p53_r71_pl : PLift (noRun gaps_p53_r71 11 = true) := ⟨by decide +kernel⟩
private def gaps_p53_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 84, 95, 109, 120, 152, 157, 161, 166, 170, 193, 197, 202, 206, 211, 254]
private def seed_p53_r73_pl : PLift (seedCheck32 gaps_p53_r73 174105 254 957 137328 365 [1, 3, 5, 9, 15, 45, 53, 73, 159, 219, 265, 365] [477, 657, 795, 1095, 2385, 3285, 3869, 11607, 19345, 34821, 58035] [53, 73]) := ⟨by decide +kernel⟩
private def norun_p53_r73_pl : PLift (noRun gaps_p53_r73 11 = true) := ⟨by decide +kernel⟩
private def gaps_p53_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 90, 105, 120, 158, 166, 170, 199, 203, 211]
private def seed_p53_r79_pl : PLift (seedCheck32 gaps_p53_r79 188415 211 659 148333 265 [1, 3, 5, 9, 15, 45, 53, 79, 159, 237, 265] [395, 477, 711, 795, 1185, 2385, 3555, 4187, 12561, 20935, 37683, 62805] [53, 79]) := ⟨by decide +kernel⟩
private def norun_p53_r79_pl : PLift (noRun gaps_p53_r79 11 = true) := ⟨by decide +kernel⟩
private def gaps_p59_r61 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 95, 96, 97, 98, 99, 100, 101, 102, 103, 142, 146, 151, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 167, 172, 176, 214, 217, 218, 219, 220, 221, 224, 278, 279, 280, 339, 456, 459, 462, 519]
private def seed_p59_r61_pl : PLift (seedCheck32 gaps_p59_r61 161955 519 1169 127685 531 [1, 3, 5, 9, 15, 45, 59, 61, 177, 183, 295, 305, 531] [549, 885, 915, 2655, 2745, 3599, 10797, 17995, 32391, 53985] [59, 61]) := ⟨by decide +kernel⟩
private def norun_p59_r61_pl : PLift (noRun gaps_p59_r61 11 = true) := ⟨by decide +kernel⟩
private def gaps_p59_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 93, 98, 101, 102, 103, 106, 111, 148, 152, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 173, 208, 212]
private def seed_p59_r67_pl : PLift (seedCheck32 gaps_p59_r67 177885 212 664 140142 295 [1, 3, 5, 9, 15, 45, 59, 67, 177, 201, 295] [335, 531, 603, 885, 1005, 2655, 3015, 3953, 11859, 19765, 35577, 59295] [59, 67]) := ⟨by decide +kernel⟩
private def norun_p59_r67_pl : PLift (noRun gaps_p59_r67 11 = true) := ⟨by decide +kernel⟩
private def gaps_p59_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 93, 97, 102, 106, 111, 115, 152, 156, 161, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 211, 212, 215, 220, 224]
private def seed_p59_r71_pl : PLift (seedCheck32 gaps_p59_r71 188505 224 668 148230 295 [1, 3, 5, 9, 15, 45, 59, 71, 177, 213, 295] [355, 531, 639, 885, 1065, 2655, 3195, 4189, 12567, 20945, 37701, 62835] [59, 71]) := ⟨by decide +kernel⟩
private def norun_p59_r71_pl : PLift (noRun gaps_p59_r71 11 = true) := ⟨by decide +kernel⟩
private def gaps_p59_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 95, 99, 111, 115, 154, 158, 163, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 179, 184, 188, 199, 203, 208, 211, 212, 213, 214, 215, 216, 217, 218, 221]
private def seed_p59_r73_pl : PLift (seedCheck32 gaps_p59_r73 193815 221 1044 152283 365 [1, 3, 5, 9, 15, 45, 59, 73, 177, 219, 295, 365] [531, 657, 885, 1095, 2655, 3285, 4307, 12921, 21535, 38763, 64605] [59, 73]) := ⟨by decide +kernel⟩
private def norun_p59_r73_pl : PLift (noRun gaps_p59_r73 11 = true) := ⟨by decide +kernel⟩
private def gaps_p59_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 81, 90, 101, 115, 126, 135, 160, 164, 169, 172, 173, 174, 175, 176, 179, 214, 217, 218, 219, 220, 221, 224, 229, 233, 278]
private def seed_p59_r79_pl : PLift (seedCheck32 gaps_p59_r79 209745 278 1041 164376 395 [1, 3, 5, 9, 15, 45, 59, 79, 177, 237, 295, 395] [531, 711, 885, 1185, 2655, 3555, 4661, 13983, 23305, 41949, 69915] [59, 79]) := ⟨by decide +kernel⟩
private def norun_p59_r79_pl : PLift (noRun gaps_p59_r79 11 = true) := ⟨by decide +kernel⟩
private def gaps_p61_r67 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 98, 101, 102, 103, 104, 105, 108, 150, 154, 159, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 175, 180, 223, 227, 235, 239, 485]
private def seed_p61_r67_pl : PLift (seedCheck32 gaps_p61_r67 183915 485 1293 144447 549 [1, 3, 5, 9, 15, 45, 61, 67, 183, 201, 305, 335, 549] [603, 915, 1005, 2745, 3015, 4087, 12261, 20435, 36783, 61305] [61, 67]) := ⟨by decide +kernel⟩
private def norun_p61_r67_pl : PLift (noRun gaps_p61_r67 11 = true) := ⟨by decide +kernel⟩
private def gaps_p61_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 97, 102, 105, 108, 113, 154, 158, 163, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 179, 220, 224, 235, 239]
private def seed_p61_r71_pl : PLift (seedCheck32 gaps_p61_r71 194895 239 671 153057 305 [1, 3, 5, 9, 15, 45, 61, 71, 183, 213, 305] [355, 549, 639, 915, 1065, 2745, 3195, 4331, 12993, 21655, 38979, 64965] [61, 71]) := ⟨by decide +kernel⟩
private def norun_p61_r71_pl : PLift (noRun gaps_p61_r71 11 = true) := ⟨by decide +kernel⟩
private def gaps_p61_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 95, 99, 104, 108, 113, 117, 156, 160, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 181, 190, 205, 214, 217, 218, 221, 226, 230, 400, 409]
private def seed_p61_r73_pl : PLift (seedCheck32 gaps_p61_r73 200385 409 1423 157069 549 [1, 3, 5, 9, 15, 45, 61, 73, 183, 219, 305, 365, 549] [657, 915, 1095, 2745, 3285, 4453, 13359, 22265, 40077, 66795] [61, 73]) := ⟨by decide +kernel⟩
private def norun_p61_r73_pl : PLift (noRun gaps_p61_r73 11 = true) := ⟨by decide +kernel⟩
private def gaps_p61_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 101, 105, 113, 117, 162, 166, 171, 174, 175, 176, 177, 178, 179, 180, 181, 182, 219, 220, 221, 222, 223, 224, 225, 226, 227, 230, 235, 239, 284]
private def seed_p61_r79_pl : PLift (seedCheck32 gaps_p61_r79 216855 284 1053 169740 395 [1, 3, 5, 9, 15, 45, 61, 79, 183, 237, 305, 395] [549, 711, 915, 1185, 2745, 3555, 4819, 14457, 24095, 43371, 72285] [61, 79]) := ⟨by decide +kernel⟩
private def norun_p61_r79_pl : PLift (noRun gaps_p61_r79 11 = true) := ⟨by decide +kernel⟩
private def gaps_p67_r71 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 93, 102, 105, 106, 107, 108, 109, 110, 111, 114, 123, 160, 164, 169, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 185, 190, 194, 235, 239, 244, 248, 253, 257, 306, 315, 324, 377, 391]
private def seed_p67_r71_pl : PLift (seedCheck32 gaps_p67_r71 214065 391 1531 167431 603 [1, 3, 5, 9, 15, 45, 67, 71, 201, 213, 335, 355, 603] [639, 1005, 1065, 3015, 3195, 4757, 14271, 23785, 42813, 71355] [67, 71]) := ⟨by decide +kernel⟩
private def norun_p67_r71_pl : PLift (noRun gaps_p67_r71 11 = true) := ⟨by decide +kernel⟩
private def gaps_p67_r73 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 104, 107, 108, 109, 110, 111, 114, 162, 166, 171, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 187, 192, 196, 241, 245, 253, 257, 527, 531]
private def seed_p67_r73_pl : PLift (seedCheck32 gaps_p67_r73 220095 531 1409 171869 603 [1, 3, 5, 9, 15, 45, 67, 73, 201, 219, 335, 365, 603] [657, 1005, 1095, 3015, 3285, 4891, 14673, 24455, 44019, 73365] [67, 73]) := ⟨by decide +kernel⟩
private def norun_p67_r73_pl : PLift (noRun gaps_p67_r73 11 = true) := ⟨by decide +kernel⟩
private def gaps_p67_r79 : List ℕ := [2, 7, 11, 22, 26, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 52, 56, 101, 105, 110, 114, 119, 123, 168, 172, 177, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 227, 232, 235, 236, 239, 244, 248]
private def seed_p67_r79_pl : PLift (seedCheck32 gaps_p67_r79 238185 248 748 185886 335 [1, 3, 5, 9, 15, 45, 67, 79, 201, 237, 335] [395, 603, 711, 1005, 1185, 3015, 3555, 5293, 15879, 26465, 47637, 79395] [67, 79]) := ⟨by decide +kernel⟩
private def norun_p67_r79_pl : PLift (noRun gaps_p67_r79 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_5_pl : PLift (testOdd (bootStepGen 40455 8 90000000000 7 40455 74880) 14 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_5 : testOdd (bootStepGen 40455 8 90000000000 7 40455 74880) 14 33 = true := bg_o_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_6_pl : PLift (testOdd (bootStepGen 40455 8 90000000000 7 40455 74880) 26 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_6 : testOdd (bootStepGen 40455 8 90000000000 7 40455 74880) 26 61 = true := bg_o_6_pl.down
theorem bg_c_7 : testOdd (bootStepGen 40455 8 90000000000 7 40455 74880) 40 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_5 bg_o_6
theorem pl_eb_4 : bootGen 40455 8 90000000000 8 33 40455 74880 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_7
theorem pl_h1_3 : (Nat.ble 90000000000 40455 || (bootGen 40455 8 90000000000 8 33) 40455 74880) = true := or_right_true pl_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_8_pl : PLift (powLoop 31 90000000000 (bootGen 40455 8 90000000000 8 33) 29 40455 74880 2340 = true) := ⟨by decide +kernel⟩
theorem pl_h2_8 : powLoop 31 90000000000 (bootGen 40455 8 90000000000 8 33) 29 40455 74880 2340 = true := pl_h2_8_pl.down
theorem pl_eb_2 : powLoop 31 90000000000 (bootGen 40455 8 90000000000 8 33) 30 1305 2340 2340 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_3 pl_h2_8
theorem pl_h1_1 : (Nat.ble 90000000000 1305 || scanBoot_p29_r31 1305 2340) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_9_pl : PLift (powLoop 29 90000000000 scanBoot_p29_r31 29 1305 2340 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_9 : powLoop 29 90000000000 scanBoot_p29_r31 29 1305 2340 78 = true := pl_h2_9_pl.down
theorem cert_boot_p29_r31 : powLoop 29 90000000000 scanBoot_p29_r31 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_10_pl : PLift ((Nat.ble 95000000000 1305 || scanBoot_p29_r37 1305 2340) = true) := ⟨by decide +kernel⟩
theorem pl_h1_10 : (Nat.ble 95000000000 1305 || scanBoot_p29_r37 1305 2340) = true := pl_h1_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_11_pl : PLift (powLoop 29 95000000000 scanBoot_p29_r37 29 1305 2340 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_11 : powLoop 29 95000000000 scanBoot_p29_r37 29 1305 2340 78 = true := pl_h2_11_pl.down
theorem cert_boot_p29_r37 : powLoop 29 95000000000 scanBoot_p29_r37 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_10 pl_h2_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_12_pl : PLift ((Nat.ble 1000000000000000000000 1305 || scanWalk_p29_r37_36 1305 2340) = true) := ⟨by decide +kernel⟩
theorem pl_h1_12 : (Nat.ble 1000000000000000000000 1305 || scanWalk_p29_r37_36 1305 2340) = true := pl_h1_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_16_pl : PLift ((Nat.ble 1000000000000000000000 1400265 || (walk 36 12 3 39) 1400265 2581644) = true) := ⟨by decide +kernel⟩
theorem pl_h1_16 : (Nat.ble 1000000000000000000000 1400265 || (walk 36 12 3 39) 1400265 2581644) = true := pl_h1_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_17_pl : PLift (powLoop 37 1000000000000000000000 (walk 36 12 3 39) 29 1400265 2581644 67938 = true) := ⟨by decide +kernel⟩
theorem pl_h2_17 : powLoop 37 1000000000000000000000 (walk 36 12 3 39) 29 1400265 2581644 67938 = true := pl_h2_17_pl.down
theorem pl_eb_15 : powLoop 37 1000000000000000000000 (walk 36 12 3 39) 30 37845 67938 67938 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_16 pl_h2_17
theorem pl_h1_14 : (Nat.ble 1000000000000000000000 37845 || scanWalk_p29_r37_36 37845 67938) = true := or_right_true pl_eb_15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_18_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r37_36 28 37845 67938 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_18 : powLoop 29 1000000000000000000000 scanWalk_p29_r37_36 28 37845 67938 78 = true := pl_h2_18_pl.down
theorem pl_h2_13 : powLoop 29 1000000000000000000000 scanWalk_p29_r37_36 29 1305 2340 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_14 pl_h2_18
theorem cert_walk_p29_r37_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r37_36 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_12 pl_h2_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r41_pl : PLift (powLoop 29 78000000000 scanBoot_p29_r41 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r41 : powLoop 29 78000000000 scanBoot_p29_r41 30 45 78 78 = true := cert_boot_p29_r41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r41_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r41_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r41_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r41_36 30 45 78 78 = true := cert_walk_p29_r41_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r43_pl : PLift (powLoop 29 71000000000 scanBoot_p29_r43 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r43 : powLoop 29 71000000000 scanBoot_p29_r43 30 45 78 78 = true := cert_boot_p29_r43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r43_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r43_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r43_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r43_36 30 45 78 78 = true := cert_walk_p29_r43_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r47_pl : PLift (powLoop 29 90000000000 scanBoot_p29_r47 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r47 : powLoop 29 90000000000 scanBoot_p29_r47 30 45 78 78 = true := cert_boot_p29_r47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r47_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r47_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r47_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r47_36 30 45 78 78 = true := cert_walk_p29_r47_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r53_pl : PLift (powLoop 29 71000000000 scanBoot_p29_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r53 : powLoop 29 71000000000 scanBoot_p29_r53 30 45 78 78 = true := cert_boot_p29_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r53_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r53_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r53_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r53_36 30 45 78 78 = true := cert_walk_p29_r53_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r59_pl : PLift (powLoop 29 78000000000 scanBoot_p29_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r59 : powLoop 29 78000000000 scanBoot_p29_r59 30 45 78 78 = true := cert_boot_p29_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r59_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r59_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r59_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r59_36 30 45 78 78 = true := cert_walk_p29_r59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r61_pl : PLift (powLoop 29 71000000000 scanBoot_p29_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r61 : powLoop 29 71000000000 scanBoot_p29_r61 30 45 78 78 = true := cert_boot_p29_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r61_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r61_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r61_36 30 45 78 78 = true := cert_walk_p29_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r67_pl : PLift (powLoop 29 71000000000 scanBoot_p29_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r67 : powLoop 29 71000000000 scanBoot_p29_r67 30 45 78 78 = true := cert_boot_p29_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r67_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r67_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r67_36 30 45 78 78 = true := cert_walk_p29_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r71_pl : PLift (powLoop 29 71000000000 scanBoot_p29_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r71 : powLoop 29 71000000000 scanBoot_p29_r71 30 45 78 78 = true := cert_boot_p29_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r71_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r71_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r71_36 30 45 78 78 = true := cert_walk_p29_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r73_pl : PLift (powLoop 29 78000000000 scanBoot_p29_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r73 : powLoop 29 78000000000 scanBoot_p29_r73 30 45 78 78 = true := cert_boot_p29_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r73_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r73_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r73_36 30 45 78 78 = true := cert_walk_p29_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r79_pl : PLift (powLoop 29 78000000000 scanBoot_p29_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r79 : powLoop 29 78000000000 scanBoot_p29_r79 30 45 78 78 = true := cert_boot_p29_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r79_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r79_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r79_36 30 45 78 78 = true := cert_walk_p29_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r83_pl : PLift (powLoop 29 78000000000 scanBoot_p29_r83 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r83 : powLoop 29 78000000000 scanBoot_p29_r83 30 45 78 78 = true := cert_boot_p29_r83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r83_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r83_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r83_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r83_36 30 45 78 78 = true := cert_walk_p29_r83_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p29_r89_pl : PLift (powLoop 29 90000000000 scanBoot_p29_r89 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p29_r89 : powLoop 29 90000000000 scanBoot_p29_r89 30 45 78 78 = true := cert_boot_p29_r89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r89_36_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r89_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r89_36 : powLoop 29 1000000000000000000000 scanWalk_p29_r89_36 30 45 78 78 = true := cert_walk_p29_r89_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p29_r89_216_pl : PLift (powLoop 29 1000000000000000000000 scanWalk_p29_r89_216 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p29_r89_216 : powLoop 29 1000000000000000000000 scanWalk_p29_r89_216 30 45 78 78 = true := cert_walk_p29_r89_216_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r37_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r37 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r37 : powLoop 31 71000000000 scanBoot_p31_r37 30 45 78 78 = true := cert_boot_p31_r37_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r41_pl : PLift (powLoop 31 78000000000 scanBoot_p31_r41 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r41 : powLoop 31 78000000000 scanBoot_p31_r41 30 45 78 78 = true := cert_boot_p31_r41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r43_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r43 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r43 : powLoop 31 71000000000 scanBoot_p31_r43 30 45 78 78 = true := cert_boot_p31_r43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r43_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r43_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r43_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r43_42 30 45 78 78 = true := cert_walk_p31_r43_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r47_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r47 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r47 : powLoop 31 71000000000 scanBoot_p31_r47 30 45 78 78 = true := cert_boot_p31_r47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r47_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r47_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r47_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r47_42 30 45 78 78 = true := cert_walk_p31_r47_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r53_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r53 : powLoop 31 71000000000 scanBoot_p31_r53 30 45 78 78 = true := cert_boot_p31_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r53_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r53_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r53_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r53_42 30 45 78 78 = true := cert_walk_p31_r53_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r59_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r59 : powLoop 31 71000000000 scanBoot_p31_r59 30 45 78 78 = true := cert_boot_p31_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r59_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r59_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r59_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r59_42 30 45 78 78 = true := cert_walk_p31_r59_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r61_pl : PLift (powLoop 31 78000000000 scanBoot_p31_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r61 : powLoop 31 78000000000 scanBoot_p31_r61 30 45 78 78 = true := cert_boot_p31_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r61_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r61_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r61_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r61_42 30 45 78 78 = true := cert_walk_p31_r61_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r67_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r67 : powLoop 31 71000000000 scanBoot_p31_r67 30 45 78 78 = true := cert_boot_p31_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r67_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r67_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r67_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r67_42 30 45 78 78 = true := cert_walk_p31_r67_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r71_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r71 : powLoop 31 71000000000 scanBoot_p31_r71 30 45 78 78 = true := cert_boot_p31_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r71_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r71_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r71_42 30 45 78 78 = true := cert_walk_p31_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r73_pl : PLift (powLoop 31 78000000000 scanBoot_p31_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r73 : powLoop 31 78000000000 scanBoot_p31_r73 30 45 78 78 = true := cert_boot_p31_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r73_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r73_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r73_42 30 45 78 78 = true := cert_walk_p31_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r79_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r79 : powLoop 31 71000000000 scanBoot_p31_r79 30 45 78 78 = true := cert_boot_p31_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r79_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r79_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r79_42 30 45 78 78 = true := cert_walk_p31_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r83_pl : PLift (powLoop 31 71000000000 scanBoot_p31_r83 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r83 : powLoop 31 71000000000 scanBoot_p31_r83 30 45 78 78 = true := cert_boot_p31_r83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r83_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r83_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r83_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r83_42 30 45 78 78 = true := cert_walk_p31_r83_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p31_r89_pl : PLift (powLoop 31 78000000000 scanBoot_p31_r89 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p31_r89 : powLoop 31 78000000000 scanBoot_p31_r89 30 45 78 78 = true := cert_boot_p31_r89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p31_r89_42_pl : PLift (powLoop 31 1000000000000000000000 scanWalk_p31_r89_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p31_r89_42 : powLoop 31 1000000000000000000000 scanWalk_p31_r89_42 30 45 78 78 = true := cert_walk_p31_r89_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r41_pl : PLift (powLoop 37 110000000000 scanBoot_p37_r41 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r41 : powLoop 37 110000000000 scanBoot_p37_r41 30 45 78 78 = true := cert_boot_p37_r41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_25_pl : PLift ((Nat.ble ((10^21-1)/43+1) 2935395 || (walk 36 11 2 (43+2)) 2935395 5477472) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_25 : (Nat.ble ((10^21-1)/43+1) 2935395 || (walk 36 11 2 (43+2)) 2935395 5477472) = true := wk_wh1_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_26_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 36 11 2 (43+2)) 29 2935395 5477472 124488 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_26 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 2 (43+2)) 29 2935395 5477472 124488 = true := wk_wh2_26_pl.down
theorem wk_wp43_24 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 2 (43+2)) 30 68265 124488 124488 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_25 wk_wh2_26
theorem wk_wo_23 : testOdd (walkStepPred 36 11 3 68265 124488) 1 43 = true := testOdd_one (or_right_true wk_wp43_24)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_27_pl : PLift (testOdd (walkStepPred 36 11 3 68265 124488) 7 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_27 : testOdd (walkStepPred 36 11 3 68265 124488) 7 45 = true := wk_wo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_28_pl : PLift (testOdd (walkStepPred 36 11 3 68265 124488) 19 59 = true) := ⟨by decide +kernel⟩
theorem wk_wo_28 : testOdd (walkStepPred 36 11 3 68265 124488) 19 59 = true := wk_wo_28_pl.down
theorem wk_wc_29 : testOdd (walkStepPred 36 11 3 68265 124488) 8 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_23 wk_wo_27
theorem wk_wc_30 : testOdd (walkStepPred 36 11 3 68265 124488) 27 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_29 wk_wo_28
theorem pl_eb_22 : walk 36 12 3 43 68265 124488 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_30
theorem pl_h1_21 : (Nat.ble 1000000000000000000000 68265 || (walk 36 12 3 43) 68265 124488) = true := or_right_true pl_eb_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_31_pl : PLift (powLoop 41 1000000000000000000000 (walk 36 12 3 43) 29 68265 124488 2964 = true) := ⟨by decide +kernel⟩
theorem pl_h2_31 : powLoop 41 1000000000000000000000 (walk 36 12 3 43) 29 68265 124488 2964 = true := pl_h2_31_pl.down
theorem pl_eb_20 : powLoop 41 1000000000000000000000 (walk 36 12 3 43) 30 1665 2964 2964 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_21 pl_h2_31
theorem pl_h1_19 : (Nat.ble 1000000000000000000000 1665 || scanWalk_p37_r41_36 1665 2964) = true := or_right_true pl_eb_20
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_32_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r41_36 29 1665 2964 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_32 : powLoop 37 1000000000000000000000 scanWalk_p37_r41_36 29 1665 2964 78 = true := pl_h2_32_pl.down
theorem cert_walk_p37_r41_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r41_36 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_19 pl_h2_32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r43_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r43 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r43 : powLoop 37 105000000000 scanBoot_p37_r43 30 45 78 78 = true := cert_boot_p37_r43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_37_pl : PLift (testOdd (walkStepPred 36 11 3 71595 130416) 8 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_37 : testOdd (walkStepPred 36 11 3 71595 130416) 8 45 = true := wk_wo_37_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_38_pl : PLift (testOdd (walkStepPred 36 11 3 71595 130416) 18 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_38 : testOdd (walkStepPred 36 11 3 71595 130416) 18 61 = true := wk_wo_38_pl.down
theorem wk_wc_39 : testOdd (walkStepPred 36 11 3 71595 130416) 26 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_37 wk_wo_38
theorem pl_eb_36 : walk 36 12 3 45 71595 130416 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_39
theorem pl_h1_35 : (Nat.ble 1000000000000000000000 71595 || (walk 36 12 3 45) 71595 130416) = true := or_right_true pl_eb_36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_40_pl : PLift (powLoop 43 1000000000000000000000 (walk 36 12 3 45) 29 71595 130416 2964 = true) := ⟨by decide +kernel⟩
theorem pl_h2_40 : powLoop 43 1000000000000000000000 (walk 36 12 3 45) 29 71595 130416 2964 = true := pl_h2_40_pl.down
theorem pl_eb_34 : powLoop 43 1000000000000000000000 (walk 36 12 3 45) 30 1665 2964 2964 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_35 pl_h2_40
theorem pl_h1_33 : (Nat.ble 1000000000000000000000 1665 || scanWalk_p37_r43_36 1665 2964) = true := or_right_true pl_eb_34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_41_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r43_36 29 1665 2964 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_41 : powLoop 37 1000000000000000000000 scanWalk_p37_r43_36 29 1665 2964 78 = true := pl_h2_41_pl.down
theorem cert_walk_p37_r43_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r43_36 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_33 pl_h2_41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r47_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r47 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r47 : powLoop 37 105000000000 scanBoot_p37_r47 30 45 78 78 = true := cert_boot_p37_r47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r47_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r47_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r47_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r47_36 30 45 78 78 = true := cert_walk_p37_r47_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r53_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r53 : powLoop 37 105000000000 scanBoot_p37_r53 30 45 78 78 = true := cert_boot_p37_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r53_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r53_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r53_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r53_36 30 45 78 78 = true := cert_walk_p37_r53_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r53_84_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r53_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r53_84 : powLoop 37 1000000000000000000000 scanWalk_p37_r53_84 30 45 78 78 = true := cert_walk_p37_r53_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r59_pl : PLift (powLoop 37 95000000000 scanBoot_p37_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r59 : powLoop 37 95000000000 scanBoot_p37_r59 30 45 78 78 = true := cert_boot_p37_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r59_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r59_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r59_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r59_36 30 45 78 78 = true := cert_walk_p37_r59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r61_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r61 : powLoop 37 105000000000 scanBoot_p37_r61 30 45 78 78 = true := cert_boot_p37_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r61_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r61_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r61_36 30 45 78 78 = true := cert_walk_p37_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r61_150_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r61_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r61_150 : powLoop 37 1000000000000000000000 scanWalk_p37_r61_150 30 45 78 78 = true := cert_walk_p37_r61_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r67_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r67 : powLoop 37 105000000000 scanBoot_p37_r67 30 45 78 78 = true := cert_boot_p37_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r67_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r67_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r67_36 30 45 78 78 = true := cert_walk_p37_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r71_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r71 : powLoop 37 105000000000 scanBoot_p37_r71 30 45 78 78 = true := cert_boot_p37_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r71_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r71_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r71_36 30 45 78 78 = true := cert_walk_p37_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r71_150_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r71_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r71_150 : powLoop 37 1000000000000000000000 scanWalk_p37_r71_150 30 45 78 78 = true := cert_walk_p37_r71_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r73_pl : PLift (powLoop 37 95000000000 scanBoot_p37_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r73 : powLoop 37 95000000000 scanBoot_p37_r73 30 45 78 78 = true := cert_boot_p37_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r73_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r73_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r73_36 30 45 78 78 = true := cert_walk_p37_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r73_84_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r73_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r73_84 : powLoop 37 1000000000000000000000 scanWalk_p37_r73_84 30 45 78 78 = true := cert_walk_p37_r73_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r73_108_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r73_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r73_108 : powLoop 37 1000000000000000000000 scanWalk_p37_r73_108 30 45 78 78 = true := cert_walk_p37_r73_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r79_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r79 : powLoop 37 105000000000 scanBoot_p37_r79 30 45 78 78 = true := cert_boot_p37_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r79_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r79_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r79_36 30 45 78 78 = true := cert_walk_p37_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r79_150_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r79_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r79_150 : powLoop 37 1000000000000000000000 scanWalk_p37_r79_150 30 45 78 78 = true := cert_walk_p37_r79_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r79_192_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r79_192 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r79_192 : powLoop 37 1000000000000000000000 scanWalk_p37_r79_192 30 45 78 78 = true := cert_walk_p37_r79_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r83_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r83 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r83 : powLoop 37 105000000000 scanBoot_p37_r83 30 45 78 78 = true := cert_boot_p37_r83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r83_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r83_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r83_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r83_36 30 45 78 78 = true := cert_walk_p37_r83_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p37_r89_pl : PLift (powLoop 37 105000000000 scanBoot_p37_r89 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p37_r89 : powLoop 37 105000000000 scanBoot_p37_r89 30 45 78 78 = true := cert_boot_p37_r89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r89_36_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r89_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r89_36 : powLoop 37 1000000000000000000000 scanWalk_p37_r89_36 30 45 78 78 = true := cert_walk_p37_r89_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p37_r89_84_pl : PLift (powLoop 37 1000000000000000000000 scanWalk_p37_r89_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p37_r89_84 : powLoop 37 1000000000000000000000 scanWalk_p37_r89_84 30 45 78 78 = true := cert_walk_p37_r89_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r43_pl : PLift (powLoop 41 135000000000 scanBoot_p41_r43 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r43 : powLoop 41 135000000000 scanBoot_p41_r43 30 45 78 78 = true := cert_boot_p41_r43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_46_pl : PLift (testOdd (walkStepPred 36 11 3 79335 144144) 5 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_46 : testOdd (walkStepPred 36 11 3 79335 144144) 5 45 = true := wk_wo_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_47_pl : PLift (testOdd (walkStepPred 36 11 3 79335 144144) 17 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_47 : testOdd (walkStepPred 36 11 3 79335 144144) 17 55 = true := wk_wo_47_pl.down
theorem wk_wc_48 : testOdd (walkStepPred 36 11 3 79335 144144) 22 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_46 wk_wo_47
theorem pl_eb_45 : walk 36 12 3 45 79335 144144 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_48
theorem pl_h1_44 : (Nat.ble 1000000000000000000000 79335 || (walk 36 12 3 45) 79335 144144) = true := or_right_true pl_eb_45
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_49_pl : PLift (powLoop 43 1000000000000000000000 (walk 36 12 3 45) 29 79335 144144 3276 = true) := ⟨by decide +kernel⟩
theorem pl_h2_49 : powLoop 43 1000000000000000000000 (walk 36 12 3 45) 29 79335 144144 3276 = true := pl_h2_49_pl.down
theorem pl_eb_43 : powLoop 43 1000000000000000000000 (walk 36 12 3 45) 30 1845 3276 3276 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_44 pl_h2_49
theorem pl_h1_42 : (Nat.ble 1000000000000000000000 1845 || scanWalk_p41_r43_36 1845 3276) = true := or_right_true pl_eb_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_50_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r43_36 29 1845 3276 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_50 : powLoop 41 1000000000000000000000 scanWalk_p41_r43_36 29 1845 3276 78 = true := pl_h2_50_pl.down
theorem cert_walk_p41_r43_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r43_36 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_42 pl_h2_50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r47_pl : PLift (powLoop 41 131000000000 scanBoot_p41_r47 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r47 : powLoop 41 131000000000 scanBoot_p41_r47 30 45 78 78 = true := cert_boot_p41_r47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_51_pl : PLift ((Nat.ble 1000000000000000000000 1845 || scanWalk_p41_r47_36 1845 3276) = true) := ⟨by decide +kernel⟩
theorem pl_h1_51 : (Nat.ble 1000000000000000000000 1845 || scanWalk_p41_r47_36 1845 3276) = true := pl_h1_51_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_52_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r47_36 29 1845 3276 78 = true) := ⟨by decide +kernel⟩
theorem pl_h2_52 : powLoop 41 1000000000000000000000 scanWalk_p41_r47_36 29 1845 3276 78 = true := pl_h2_52_pl.down
theorem cert_walk_p41_r47_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r47_36 30 45 78 78 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_51 pl_h2_52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r47_84_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r47_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r47_84 : powLoop 41 1000000000000000000000 scanWalk_p41_r47_84 30 45 78 78 = true := cert_walk_p41_r47_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r53_pl : PLift (powLoop 41 142000000000 scanBoot_p41_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r53 : powLoop 41 142000000000 scanBoot_p41_r53 30 45 78 78 = true := cert_boot_p41_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r53_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r53_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r53_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r53_36 30 45 78 78 = true := cert_walk_p41_r53_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r53_84_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r53_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r53_84 : powLoop 41 1000000000000000000000 scanWalk_p41_r53_84 30 45 78 78 = true := cert_walk_p41_r53_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r53_120_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r53_120 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r53_120 : powLoop 41 1000000000000000000000 scanWalk_p41_r53_120 30 45 78 78 = true := cert_walk_p41_r53_120_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r59_pl : PLift (powLoop 41 135000000000 scanBoot_p41_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r59 : powLoop 41 135000000000 scanBoot_p41_r59 30 45 78 78 = true := cert_boot_p41_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r59_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r59_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r59_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r59_36 30 45 78 78 = true := cert_walk_p41_r59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r59_216_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r59_216 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r59_216 : powLoop 41 1000000000000000000000 scanWalk_p41_r59_216 30 45 78 78 = true := cert_walk_p41_r59_216_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r61_pl : PLift (powLoop 41 131000000000 scanBoot_p41_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r61 : powLoop 41 131000000000 scanBoot_p41_r61 30 45 78 78 = true := cert_boot_p41_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r61_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r61_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r61_36 30 45 78 78 = true := cert_walk_p41_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r67_pl : PLift (powLoop 41 131000000000 scanBoot_p41_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r67 : powLoop 41 131000000000 scanBoot_p41_r67 30 45 78 78 = true := cert_boot_p41_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r67_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r67_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r67_36 30 45 78 78 = true := cert_walk_p41_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r71_pl : PLift (powLoop 41 131000000000 scanBoot_p41_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r71 : powLoop 41 131000000000 scanBoot_p41_r71 30 45 78 78 = true := cert_boot_p41_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r71_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r71_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r71_36 30 45 78 78 = true := cert_walk_p41_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r71_108_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r71_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r71_108 : powLoop 41 1000000000000000000000 scanWalk_p41_r71_108 30 45 78 78 = true := cert_walk_p41_r71_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r73_pl : PLift (powLoop 41 131000000000 scanBoot_p41_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r73 : powLoop 41 131000000000 scanBoot_p41_r73 30 45 78 78 = true := cert_boot_p41_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r73_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r73_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r73_36 30 45 78 78 = true := cert_walk_p41_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r73_84_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r73_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r73_84 : powLoop 41 1000000000000000000000 scanWalk_p41_r73_84 30 45 78 78 = true := cert_walk_p41_r73_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r73_108_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r73_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r73_108 : powLoop 41 1000000000000000000000 scanWalk_p41_r73_108 30 45 78 78 = true := cert_walk_p41_r73_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p41_r79_pl : PLift (powLoop 41 131000000000 scanBoot_p41_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p41_r79 : powLoop 41 131000000000 scanBoot_p41_r79 30 45 78 78 = true := cert_boot_p41_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r79_36_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r79_36 : powLoop 41 1000000000000000000000 scanWalk_p41_r79_36 30 45 78 78 = true := cert_walk_p41_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r79_162_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r79_162 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r79_162 : powLoop 41 1000000000000000000000 scanWalk_p41_r79_162 30 45 78 78 = true := cert_walk_p41_r79_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p41_r79_204_pl : PLift (powLoop 41 1000000000000000000000 scanWalk_p41_r79_204 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p41_r79_204 : powLoop 41 1000000000000000000000 scanWalk_p41_r79_204 30 45 78 78 = true := cert_walk_p41_r79_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r47_pl : PLift (powLoop 43 142000000000 scanBoot_p43_r47 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r47 : powLoop 43 142000000000 scanBoot_p43_r47 30 45 78 78 = true := cert_boot_p43_r47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r47_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r47_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r47_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r47_36 30 45 78 78 = true := cert_walk_p43_r47_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r47_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r47_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r47_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r47_42 30 45 78 78 = true := cert_walk_p43_r47_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r47_84_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r47_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r47_84 : powLoop 43 1000000000000000000000 scanWalk_p43_r47_84 30 45 78 78 = true := cert_walk_p43_r47_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r47_126_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r47_126 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r47_126 : powLoop 43 1000000000000000000000 scanWalk_p43_r47_126 30 45 78 78 = true := cert_walk_p43_r47_126_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r53_pl : PLift (powLoop 43 142000000000 scanBoot_p43_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r53 : powLoop 43 142000000000 scanBoot_p43_r53 30 45 78 78 = true := cert_boot_p43_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r53_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r53_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r53_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r53_36 30 45 78 78 = true := cert_walk_p43_r53_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r53_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r53_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r53_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r53_42 30 45 78 78 = true := cert_walk_p43_r53_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r53_84_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r53_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r53_84 : powLoop 43 1000000000000000000000 scanWalk_p43_r53_84 30 45 78 78 = true := cert_walk_p43_r53_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r53_90_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r53_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r53_90 : powLoop 43 1000000000000000000000 scanWalk_p43_r53_90 30 45 78 78 = true := cert_walk_p43_r53_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r59_pl : PLift (powLoop 43 145000000000 scanBoot_p43_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r59 : powLoop 43 145000000000 scanBoot_p43_r59 30 45 78 78 = true := cert_boot_p43_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r59_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r59_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r59_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r59_36 30 45 78 78 = true := cert_walk_p43_r59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r59_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r59_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r59_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r59_42 30 45 78 78 = true := cert_walk_p43_r59_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r59_90_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r59_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r59_90 : powLoop 43 1000000000000000000000 scanWalk_p43_r59_90 30 45 78 78 = true := cert_walk_p43_r59_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r61_pl : PLift (powLoop 43 142000000000 scanBoot_p43_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r61 : powLoop 43 142000000000 scanBoot_p43_r61 30 45 78 78 = true := cert_boot_p43_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r61_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r61_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r61_36 30 45 78 78 = true := cert_walk_p43_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r61_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r61_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r61_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r61_42 30 45 78 78 = true := cert_walk_p43_r61_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r67_pl : PLift (powLoop 43 142000000000 scanBoot_p43_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r67 : powLoop 43 142000000000 scanBoot_p43_r67 30 45 78 78 = true := cert_boot_p43_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r67_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r67_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r67_36 30 45 78 78 = true := cert_walk_p43_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r67_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r67_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r67_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r67_42 30 45 78 78 = true := cert_walk_p43_r67_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r71_pl : PLift (powLoop 43 142000000000 scanBoot_p43_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r71 : powLoop 43 142000000000 scanBoot_p43_r71 30 45 78 78 = true := cert_boot_p43_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r71_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r71_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r71_36 30 45 78 78 = true := cert_walk_p43_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r71_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r71_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r71_42 30 45 78 78 = true := cert_walk_p43_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r73_pl : PLift (powLoop 43 152000000000 scanBoot_p43_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r73 : powLoop 43 152000000000 scanBoot_p43_r73 30 45 78 78 = true := cert_boot_p43_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r73_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r73_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r73_36 30 45 78 78 = true := cert_walk_p43_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r73_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r73_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r73_42 30 45 78 78 = true := cert_walk_p43_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r73_84_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r73_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r73_84 : powLoop 43 1000000000000000000000 scanWalk_p43_r73_84 30 45 78 78 = true := cert_walk_p43_r73_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r73_114_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r73_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r73_114 : powLoop 43 1000000000000000000000 scanWalk_p43_r73_114 30 45 78 78 = true := cert_walk_p43_r73_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r73_168_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r73_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r73_168 : powLoop 43 1000000000000000000000 scanWalk_p43_r73_168 30 45 78 78 = true := cert_walk_p43_r73_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p43_r79_pl : PLift (powLoop 43 142000000000 scanBoot_p43_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p43_r79 : powLoop 43 142000000000 scanBoot_p43_r79 30 45 78 78 = true := cert_boot_p43_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r79_36_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r79_36 : powLoop 43 1000000000000000000000 scanWalk_p43_r79_36 30 45 78 78 = true := cert_walk_p43_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r79_42_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r79_42 : powLoop 43 1000000000000000000000 scanWalk_p43_r79_42 30 45 78 78 = true := cert_walk_p43_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r79_90_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r79_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r79_90 : powLoop 43 1000000000000000000000 scanWalk_p43_r79_90 30 45 78 78 = true := cert_walk_p43_r79_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r79_114_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r79_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r79_114 : powLoop 43 1000000000000000000000 scanWalk_p43_r79_114 30 45 78 78 = true := cert_walk_p43_r79_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p43_r79_210_pl : PLift (powLoop 43 1000000000000000000000 scanWalk_p43_r79_210 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p43_r79_210 : powLoop 43 1000000000000000000000 scanWalk_p43_r79_210 30 45 78 78 = true := cert_walk_p43_r79_210_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r53_pl : PLift (powLoop 47 155000000000 scanBoot_p47_r53 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r53 : powLoop 47 155000000000 scanBoot_p47_r53 30 45 78 78 = true := cert_boot_p47_r53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r53_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r53_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r53_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r53_36 30 45 78 78 = true := cert_walk_p47_r53_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r53_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r53_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r53_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r53_42 30 45 78 78 = true := cert_walk_p47_r53_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r53_84_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r53_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r53_84 : powLoop 47 1000000000000000000000 scanWalk_p47_r53_84 30 45 78 78 = true := cert_walk_p47_r53_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r53_90_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r53_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r53_90 : powLoop 47 1000000000000000000000 scanWalk_p47_r53_90 30 45 78 78 = true := cert_walk_p47_r53_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r53_138_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r53_138 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r53_138 : powLoop 47 1000000000000000000000 scanWalk_p47_r53_138 30 45 78 78 = true := cert_walk_p47_r53_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r59_pl : PLift (powLoop 47 152000000000 scanBoot_p47_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r59 : powLoop 47 152000000000 scanBoot_p47_r59 30 45 78 78 = true := cert_boot_p47_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r59_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r59_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r59_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r59_36 30 45 78 78 = true := cert_walk_p47_r59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r59_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r59_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r59_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r59_42 30 45 78 78 = true := cert_walk_p47_r59_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r59_90_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r59_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r59_90 : powLoop 47 1000000000000000000000 scanWalk_p47_r59_90 30 45 78 78 = true := cert_walk_p47_r59_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r61_pl : PLift (powLoop 47 155000000000 scanBoot_p47_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r61 : powLoop 47 155000000000 scanBoot_p47_r61 30 45 78 78 = true := cert_boot_p47_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r61_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r61_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r61_36 30 45 78 78 = true := cert_walk_p47_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r61_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r61_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r61_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r61_42 30 45 78 78 = true := cert_walk_p47_r61_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r67_pl : PLift (powLoop 47 152000000000 scanBoot_p47_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r67 : powLoop 47 152000000000 scanBoot_p47_r67 30 45 78 78 = true := cert_boot_p47_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r67_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r67_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r67_36 30 45 78 78 = true := cert_walk_p47_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r67_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r67_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r67_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r67_42 30 45 78 78 = true := cert_walk_p47_r67_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r71_pl : PLift (powLoop 47 152000000000 scanBoot_p47_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r71 : powLoop 47 152000000000 scanBoot_p47_r71 30 45 78 78 = true := cert_boot_p47_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r71_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r71_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r71_36 30 45 78 78 = true := cert_walk_p47_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r71_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r71_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r71_42 30 45 78 78 = true := cert_walk_p47_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r71_114_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r71_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r71_114 : powLoop 47 1000000000000000000000 scanWalk_p47_r71_114 30 45 78 78 = true := cert_walk_p47_r71_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r73_pl : PLift (powLoop 47 152000000000 scanBoot_p47_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r73 : powLoop 47 152000000000 scanBoot_p47_r73 30 45 78 78 = true := cert_boot_p47_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r73_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r73_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r73_36 30 45 78 78 = true := cert_walk_p47_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r73_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r73_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r73_42 30 45 78 78 = true := cert_walk_p47_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r73_84_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r73_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r73_84 : powLoop 47 1000000000000000000000 scanWalk_p47_r73_84 30 45 78 78 = true := cert_walk_p47_r73_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r73_114_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r73_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r73_114 : powLoop 47 1000000000000000000000 scanWalk_p47_r73_114 30 45 78 78 = true := cert_walk_p47_r73_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p47_r79_pl : PLift (powLoop 47 152000000000 scanBoot_p47_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p47_r79 : powLoop 47 152000000000 scanBoot_p47_r79 30 45 78 78 = true := cert_boot_p47_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r79_36_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r79_36 : powLoop 47 1000000000000000000000 scanWalk_p47_r79_36 30 45 78 78 = true := cert_walk_p47_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r79_42_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r79_42 : powLoop 47 1000000000000000000000 scanWalk_p47_r79_42 30 45 78 78 = true := cert_walk_p47_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r79_90_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r79_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r79_90 : powLoop 47 1000000000000000000000 scanWalk_p47_r79_90 30 45 78 78 = true := cert_walk_p47_r79_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r79_114_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r79_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r79_114 : powLoop 47 1000000000000000000000 scanWalk_p47_r79_114 30 45 78 78 = true := cert_walk_p47_r79_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p47_r79_222_pl : PLift (powLoop 47 1000000000000000000000 scanWalk_p47_r79_222 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p47_r79_222 : powLoop 47 1000000000000000000000 scanWalk_p47_r79_222 30 45 78 78 = true := cert_walk_p47_r79_222_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_r59_pl : PLift (powLoop 53 155000000000 scanBoot_p53_r59 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53_r59 : powLoop 53 155000000000 scanBoot_p53_r59 30 45 78 78 = true := cert_boot_p53_r59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_36_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_36 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_36 30 45 78 78 = true := cert_walk_p53_r59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_42_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_42 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_42 30 45 78 78 = true := cert_walk_p53_r59_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_90_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_90 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_90 30 45 78 78 = true := cert_walk_p53_r59_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_96_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_96 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_96 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_96 30 45 78 78 = true := cert_walk_p53_r59_96_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_138_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_138 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_138 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_138 30 45 78 78 = true := cert_walk_p53_r59_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_150_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_150 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_150 30 45 78 78 = true := cert_walk_p53_r59_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r59_156_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r59_156 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r59_156 : powLoop 53 1000000000000000000000 scanWalk_p53_r59_156 30 45 78 78 = true := cert_walk_p53_r59_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_r61_pl : PLift (powLoop 53 155000000000 scanBoot_p53_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53_r61 : powLoop 53 155000000000 scanBoot_p53_r61 30 45 78 78 = true := cert_boot_p53_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r61_36_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r61_36 : powLoop 53 1000000000000000000000 scanWalk_p53_r61_36 30 45 78 78 = true := cert_walk_p53_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r61_42_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r61_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r61_42 : powLoop 53 1000000000000000000000 scanWalk_p53_r61_42 30 45 78 78 = true := cert_walk_p53_r61_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r61_96_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r61_96 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r61_96 : powLoop 53 1000000000000000000000 scanWalk_p53_r61_96 30 45 78 78 = true := cert_walk_p53_r61_96_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r61_150_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r61_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r61_150 : powLoop 53 1000000000000000000000 scanWalk_p53_r61_150 30 45 78 78 = true := cert_walk_p53_r61_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r61_156_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r61_156 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r61_156 : powLoop 53 1000000000000000000000 scanWalk_p53_r61_156 30 45 78 78 = true := cert_walk_p53_r61_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_r67_pl : PLift (powLoop 53 155000000000 scanBoot_p53_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53_r67 : powLoop 53 155000000000 scanBoot_p53_r67 30 45 78 78 = true := cert_boot_p53_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r67_36_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r67_36 : powLoop 53 1000000000000000000000 scanWalk_p53_r67_36 30 45 78 78 = true := cert_walk_p53_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r67_42_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r67_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r67_42 : powLoop 53 1000000000000000000000 scanWalk_p53_r67_42 30 45 78 78 = true := cert_walk_p53_r67_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r67_156_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r67_156 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r67_156 : powLoop 53 1000000000000000000000 scanWalk_p53_r67_156 30 45 78 78 = true := cert_walk_p53_r67_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_r71_pl : PLift (powLoop 53 155000000000 scanBoot_p53_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53_r71 : powLoop 53 155000000000 scanBoot_p53_r71 30 45 78 78 = true := cert_boot_p53_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r71_36_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r71_36 : powLoop 53 1000000000000000000000 scanWalk_p53_r71_36 30 45 78 78 = true := cert_walk_p53_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r71_42_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r71_42 : powLoop 53 1000000000000000000000 scanWalk_p53_r71_42 30 45 78 78 = true := cert_walk_p53_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r71_150_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r71_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r71_150 : powLoop 53 1000000000000000000000 scanWalk_p53_r71_150 30 45 78 78 = true := cert_walk_p53_r71_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r71_252_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r71_252 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r71_252 : powLoop 53 1000000000000000000000 scanWalk_p53_r71_252 30 45 78 78 = true := cert_walk_p53_r71_252_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_r73_pl : PLift (powLoop 53 155000000000 scanBoot_p53_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53_r73 : powLoop 53 155000000000 scanBoot_p53_r73 30 45 78 78 = true := cert_boot_p53_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r73_36_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r73_36 : powLoop 53 1000000000000000000000 scanWalk_p53_r73_36 30 45 78 78 = true := cert_walk_p53_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r73_42_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r73_42 : powLoop 53 1000000000000000000000 scanWalk_p53_r73_42 30 45 78 78 = true := cert_walk_p53_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r73_84_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r73_84 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r73_84 : powLoop 53 1000000000000000000000 scanWalk_p53_r73_84 30 45 78 78 = true := cert_walk_p53_r73_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r73_120_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r73_120 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r73_120 : powLoop 53 1000000000000000000000 scanWalk_p53_r73_120 30 45 78 78 = true := cert_walk_p53_r73_120_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_r79_pl : PLift (powLoop 53 152000000000 scanBoot_p53_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53_r79 : powLoop 53 152000000000 scanBoot_p53_r79 30 45 78 78 = true := cert_boot_p53_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r79_36_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r79_36 : powLoop 53 1000000000000000000000 scanWalk_p53_r79_36 30 45 78 78 = true := cert_walk_p53_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r79_42_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r79_42 : powLoop 53 1000000000000000000000 scanWalk_p53_r79_42 30 45 78 78 = true := cert_walk_p53_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r79_90_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r79_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r79_90 : powLoop 53 1000000000000000000000 scanWalk_p53_r79_90 30 45 78 78 = true := cert_walk_p53_r79_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p53_r79_120_pl : PLift (powLoop 53 1000000000000000000000 scanWalk_p53_r79_120 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p53_r79_120 : powLoop 53 1000000000000000000000 scanWalk_p53_r79_120 30 45 78 78 = true := cert_walk_p53_r79_120_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p59_r61_pl : PLift (powLoop 59 179000000000 scanBoot_p59_r61 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p59_r61 : powLoop 59 179000000000 scanBoot_p59_r61 30 45 78 78 = true := cert_boot_p59_r61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_36_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_36 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_36 30 45 78 78 = true := cert_walk_p59_r61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_42_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_42 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_42 30 45 78 78 = true := cert_walk_p59_r61_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_96_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_96 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_96 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_96 30 45 78 78 = true := cert_walk_p59_r61_96_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_102_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_102 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_102 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_102 30 45 78 78 = true := cert_walk_p59_r61_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_156_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_156 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_156 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_156 30 45 78 78 = true := cert_walk_p59_r61_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_162_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_162 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_162 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_162 30 45 78 78 = true := cert_walk_p59_r61_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_456_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_456 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_456 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_456 30 45 78 78 = true := cert_walk_p59_r61_456_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r61_462_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r61_462 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r61_462 : powLoop 59 1000000000000000000000 scanWalk_p59_r61_462 30 45 78 78 = true := cert_walk_p59_r61_462_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p59_r67_pl : PLift (powLoop 59 155000000000 scanBoot_p59_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p59_r67 : powLoop 59 155000000000 scanBoot_p59_r67 30 45 78 78 = true := cert_boot_p59_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r67_36_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r67_36 : powLoop 59 1000000000000000000000 scanWalk_p59_r67_36 30 45 78 78 = true := cert_walk_p59_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r67_42_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r67_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r67_42 : powLoop 59 1000000000000000000000 scanWalk_p59_r67_42 30 45 78 78 = true := cert_walk_p59_r67_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r67_102_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r67_102 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r67_102 : powLoop 59 1000000000000000000000 scanWalk_p59_r67_102 30 45 78 78 = true := cert_walk_p59_r67_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r67_162_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r67_162 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r67_162 : powLoop 59 1000000000000000000000 scanWalk_p59_r67_162 30 45 78 78 = true := cert_walk_p59_r67_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r67_168_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r67_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r67_168 : powLoop 59 1000000000000000000000 scanWalk_p59_r67_168 30 45 78 78 = true := cert_walk_p59_r67_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p59_r71_pl : PLift (powLoop 59 155000000000 scanBoot_p59_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p59_r71 : powLoop 59 155000000000 scanBoot_p59_r71 30 45 78 78 = true := cert_boot_p59_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r71_36_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r71_36 : powLoop 59 1000000000000000000000 scanWalk_p59_r71_36 30 45 78 78 = true := cert_walk_p59_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r71_42_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r71_42 : powLoop 59 1000000000000000000000 scanWalk_p59_r71_42 30 45 78 78 = true := cert_walk_p59_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r71_102_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r71_102 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r71_102 : powLoop 59 1000000000000000000000 scanWalk_p59_r71_102 30 45 78 78 = true := cert_walk_p59_r71_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r71_156_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r71_156 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r71_156 : powLoop 59 1000000000000000000000 scanWalk_p59_r71_156 30 45 78 78 = true := cert_walk_p59_r71_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r71_168_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r71_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r71_168 : powLoop 59 1000000000000000000000 scanWalk_p59_r71_168 30 45 78 78 = true := cert_walk_p59_r71_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r71_174_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r71_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r71_174 : powLoop 59 1000000000000000000000 scanWalk_p59_r71_174 30 45 78 78 = true := cert_walk_p59_r71_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p59_r73_pl : PLift (powLoop 59 152000000000 scanBoot_p59_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p59_r73 : powLoop 59 152000000000 scanBoot_p59_r73 30 45 78 78 = true := cert_boot_p59_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r73_36_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r73_36 : powLoop 59 1000000000000000000000 scanWalk_p59_r73_36 30 45 78 78 = true := cert_walk_p59_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r73_42_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r73_42 : powLoop 59 1000000000000000000000 scanWalk_p59_r73_42 30 45 78 78 = true := cert_walk_p59_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r73_168_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r73_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r73_168 : powLoop 59 1000000000000000000000 scanWalk_p59_r73_168 30 45 78 78 = true := cert_walk_p59_r73_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r73_174_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r73_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r73_174 : powLoop 59 1000000000000000000000 scanWalk_p59_r73_174 30 45 78 78 = true := cert_walk_p59_r73_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r73_216_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r73_216 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r73_216 : powLoop 59 1000000000000000000000 scanWalk_p59_r73_216 30 45 78 78 = true := cert_walk_p59_r73_216_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p59_r79_pl : PLift (powLoop 59 155000000000 scanBoot_p59_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p59_r79 : powLoop 59 155000000000 scanBoot_p59_r79 30 45 78 78 = true := cert_boot_p59_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r79_36_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r79_36 : powLoop 59 1000000000000000000000 scanWalk_p59_r79_36 30 45 78 78 = true := cert_walk_p59_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r79_42_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r79_42 : powLoop 59 1000000000000000000000 scanWalk_p59_r79_42 30 45 78 78 = true := cert_walk_p59_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r79_90_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r79_90 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r79_90 : powLoop 59 1000000000000000000000 scanWalk_p59_r79_90 30 45 78 78 = true := cert_walk_p59_r79_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r79_126_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r79_126 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r79_126 : powLoop 59 1000000000000000000000 scanWalk_p59_r79_126 30 45 78 78 = true := cert_walk_p59_r79_126_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p59_r79_174_pl : PLift (powLoop 59 1000000000000000000000 scanWalk_p59_r79_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p59_r79_174 : powLoop 59 1000000000000000000000 scanWalk_p59_r79_174 30 45 78 78 = true := cert_walk_p59_r79_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p61_r67_pl : PLift (powLoop 61 174000000000 scanBoot_p61_r67 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p61_r67 : powLoop 61 174000000000 scanBoot_p61_r67 30 45 78 78 = true := cert_boot_p61_r67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_36_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_36 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_36 30 45 78 78 = true := cert_walk_p61_r67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_42_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_42 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_42 30 45 78 78 = true := cert_walk_p61_r67_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_102_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_102 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_102 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_102 30 45 78 78 = true := cert_walk_p61_r67_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_108_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_108 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_108 30 45 78 78 = true := cert_walk_p61_r67_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_150_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_150 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_150 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_150 30 45 78 78 = true := cert_walk_p61_r67_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_162_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_162 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_162 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_162 30 45 78 78 = true := cert_walk_p61_r67_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_168_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_168 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_168 30 45 78 78 = true := cert_walk_p61_r67_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r67_180_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r67_180 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r67_180 : powLoop 61 1000000000000000000000 scanWalk_p61_r67_180 30 45 78 78 = true := cert_walk_p61_r67_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p61_r71_pl : PLift (powLoop 61 155000000000 scanBoot_p61_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p61_r71 : powLoop 61 155000000000 scanBoot_p61_r71 30 45 78 78 = true := cert_boot_p61_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r71_36_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r71_36 : powLoop 61 1000000000000000000000 scanWalk_p61_r71_36 30 45 78 78 = true := cert_walk_p61_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r71_42_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r71_42 : powLoop 61 1000000000000000000000 scanWalk_p61_r71_42 30 45 78 78 = true := cert_walk_p61_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r71_102_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r71_102 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r71_102 : powLoop 61 1000000000000000000000 scanWalk_p61_r71_102 30 45 78 78 = true := cert_walk_p61_r71_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r71_108_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r71_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r71_108 : powLoop 61 1000000000000000000000 scanWalk_p61_r71_108 30 45 78 78 = true := cert_walk_p61_r71_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r71_168_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r71_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r71_168 : powLoop 61 1000000000000000000000 scanWalk_p61_r71_168 30 45 78 78 = true := cert_walk_p61_r71_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r71_174_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r71_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r71_174 : powLoop 61 1000000000000000000000 scanWalk_p61_r71_174 30 45 78 78 = true := cert_walk_p61_r71_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p61_r73_pl : PLift (powLoop 61 165000000000 scanBoot_p61_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p61_r73 : powLoop 61 165000000000 scanBoot_p61_r73 30 45 78 78 = true := cert_boot_p61_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r73_36_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r73_36 : powLoop 61 1000000000000000000000 scanWalk_p61_r73_36 30 45 78 78 = true := cert_walk_p61_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r73_42_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r73_42 : powLoop 61 1000000000000000000000 scanWalk_p61_r73_42 30 45 78 78 = true := cert_walk_p61_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r73_108_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r73_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r73_108 : powLoop 61 1000000000000000000000 scanWalk_p61_r73_108 30 45 78 78 = true := cert_walk_p61_r73_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r73_156_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r73_156 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r73_156 : powLoop 61 1000000000000000000000 scanWalk_p61_r73_156 30 45 78 78 = true := cert_walk_p61_r73_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r73_168_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r73_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r73_168 : powLoop 61 1000000000000000000000 scanWalk_p61_r73_168 30 45 78 78 = true := cert_walk_p61_r73_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r73_174_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r73_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r73_174 : powLoop 61 1000000000000000000000 scanWalk_p61_r73_174 30 45 78 78 = true := cert_walk_p61_r73_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p61_r79_pl : PLift (powLoop 61 155000000000 scanBoot_p61_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p61_r79 : powLoop 61 155000000000 scanBoot_p61_r79 30 45 78 78 = true := cert_boot_p61_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r79_36_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r79_36 : powLoop 61 1000000000000000000000 scanWalk_p61_r79_36 30 45 78 78 = true := cert_walk_p61_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r79_42_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r79_42 : powLoop 61 1000000000000000000000 scanWalk_p61_r79_42 30 45 78 78 = true := cert_walk_p61_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r79_162_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r79_162 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r79_162 : powLoop 61 1000000000000000000000 scanWalk_p61_r79_162 30 45 78 78 = true := cert_walk_p61_r79_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r79_174_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r79_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r79_174 : powLoop 61 1000000000000000000000 scanWalk_p61_r79_174 30 45 78 78 = true := cert_walk_p61_r79_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r79_180_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r79_180 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r79_180 : powLoop 61 1000000000000000000000 scanWalk_p61_r79_180 30 45 78 78 = true := cert_walk_p61_r79_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p61_r79_222_pl : PLift (powLoop 61 1000000000000000000000 scanWalk_p61_r79_222 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p61_r79_222 : powLoop 61 1000000000000000000000 scanWalk_p61_r79_222 30 45 78 78 = true := cert_walk_p61_r79_222_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p67_r71_pl : PLift (powLoop 67 165000000000 scanBoot_p67_r71 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p67_r71 : powLoop 67 165000000000 scanBoot_p67_r71 30 45 78 78 = true := cert_boot_p67_r71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_36_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_36 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_36 30 45 78 78 = true := cert_walk_p67_r71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_42_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_42 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_42 30 45 78 78 = true := cert_walk_p67_r71_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_102_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_102 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_102 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_102 30 45 78 78 = true := cert_walk_p67_r71_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_108_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_108 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_108 30 45 78 78 = true := cert_walk_p67_r71_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_114_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_114 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_114 30 45 78 78 = true := cert_walk_p67_r71_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_174_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_174 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_174 30 45 78 78 = true := cert_walk_p67_r71_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_180_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_180 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_180 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_180 30 45 78 78 = true := cert_walk_p67_r71_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_306_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_306 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_306 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_306 30 45 78 78 = true := cert_walk_p67_r71_306_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r71_324_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r71_324 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r71_324 : powLoop 67 1000000000000000000000 scanWalk_p67_r71_324 30 45 78 78 = true := cert_walk_p67_r71_324_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p67_r73_pl : PLift (powLoop 67 174000000000 scanBoot_p67_r73 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p67_r73 : powLoop 67 174000000000 scanBoot_p67_r73 30 45 78 78 = true := cert_boot_p67_r73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_36_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_36 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_36 30 45 78 78 = true := cert_walk_p67_r73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_42_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_42 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_42 30 45 78 78 = true := cert_walk_p67_r73_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_108_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_108 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_108 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_108 30 45 78 78 = true := cert_walk_p67_r73_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_114_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_114 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_114 30 45 78 78 = true := cert_walk_p67_r73_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_162_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_162 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_162 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_162 30 45 78 78 = true := cert_walk_p67_r73_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_174_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_174 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_174 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_174 30 45 78 78 = true := cert_walk_p67_r73_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_180_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_180 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_180 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_180 30 45 78 78 = true := cert_walk_p67_r73_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r73_192_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r73_192 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r73_192 : powLoop 67 1000000000000000000000 scanWalk_p67_r73_192 30 45 78 78 = true := cert_walk_p67_r73_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p67_r79_pl : PLift (powLoop 67 155000000000 scanBoot_p67_r79 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p67_r79 : powLoop 67 155000000000 scanBoot_p67_r79 30 45 78 78 = true := cert_boot_p67_r79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_36_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_36 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_36 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_36 30 45 78 78 = true := cert_walk_p67_r79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_42_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_42 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_42 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_42 30 45 78 78 = true := cert_walk_p67_r79_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_114_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_114 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_114 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_114 30 45 78 78 = true := cert_walk_p67_r79_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_168_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_168 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_168 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_168 30 45 78 78 = true := cert_walk_p67_r79_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_180_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_180 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_180 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_180 30 45 78 78 = true := cert_walk_p67_r79_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_186_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_186 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_186 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_186 30 45 78 78 = true := cert_walk_p67_r79_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_p67_r79_198_pl : PLift (powLoop 67 1000000000000000000000 scanWalk_p67_r79_198 30 45 78 78 = true) := ⟨by decide +kernel⟩
theorem cert_walk_p67_r79_198 : powLoop 67 1000000000000000000000 scanWalk_p67_r79_198 30 45 78 78 = true := cert_walk_p67_r79_198_pl.down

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

private theorem case_p29_r31 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (31 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 31^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 31^f * number ys) < 78 * powerSum 29 e * powerSum 31 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 31^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 31 f * divisorSum ys - 2 * (45 * 29^e * 31^f * number ys)) ≤ 45 * 29^e * 31^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 31 f * divisorSum ys - 2 * (45 * 29^e * 31^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 31 f * divisorSum ys - 2 * (45 * 29^e * 31^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 31^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 31 f * divisorSum ys - 2 * (45 * 29^e * 31^f * number ys) :=
  solve_H1_pair (p := 29) (r := 31) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r31)
    (g := 71) (v_lo := 3) (r_len := 1) (minM := 40455) (mult := 8) (capB := 90000000000)
    (mr := 3) (k := 246) (n_cov := 34353) (last := 93) (L := [1, 3, 5, 9, 15, 29, 31, 45, 87, 93]) (D := [145, 155, 261, 279, 435, 465, 899, 1305, 1395, 2697, 4495, 8091, 13485])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r31_pl.down norun_p29_r31_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r31 (fun z hz h2 h3 => by simp only [gaps_p29_r31, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p29_r37 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (37 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 37^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 37^f * number ys) < 78 * powerSum 29 e * powerSum 37 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 37^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 37 f * divisorSum ys - 2 * (45 * 29^e * 37^f * number ys)) ≤ 45 * 29^e * 37^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 37 f * divisorSum ys - 2 * (45 * 29^e * 37^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 37 f * divisorSum ys - 2 * (45 * 29^e * 37^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 37^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 37 f * divisorSum ys - 2 * (45 * 29^e * 37^f * number ys) :=
  solve_H1_pair (p := 29) (r := 37) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r37)
    (g := 118) (v_lo := 4) (r_len := 1) (minM := 48285) (mult := 9) (capB := 95000000000)
    (mr := 3) (k := 368) (n_cov := 40516) (last := 145) (L := [1, 3, 5, 9, 15, 29, 37, 45, 87, 111, 145]) (D := [185, 261, 333, 435, 555, 1073, 1305, 1665, 3219, 5365, 9657, 16095])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r37_pl.down norun_p29_r37_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r37 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r37, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r37_36)

private theorem case_p29_r41 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 41^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 41^f * number ys) < 78 * powerSum 29 e * powerSum 41 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 41^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 41 f * divisorSum ys - 2 * (45 * 29^e * 41^f * number ys)) ≤ 45 * 29^e * 41^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 41 f * divisorSum ys - 2 * (45 * 29^e * 41^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 41 f * divisorSum ys - 2 * (45 * 29^e * 41^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 41^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 41 f * divisorSum ys - 2 * (45 * 29^e * 41^f * number ys) :=
  solve_H1_pair (p := 29) (r := 41) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r41)
    (g := 81) (v_lo := 2) (r_len := 1) (minM := 53505) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 421) (n_cov := 44693) (last := 145) (L := [1, 3, 5, 9, 15, 29, 41, 45, 87, 123, 145]) (D := [205, 261, 369, 435, 615, 1189, 1305, 1845, 3567, 5945, 10701, 17835])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r41_pl.down norun_p29_r41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r41 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r41, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r41_36)

private theorem case_p29_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 43^f * number ys) < 78 * powerSum 29 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 43 f * divisorSum ys - 2 * (45 * 29^e * 43^f * number ys)) ≤ 45 * 29^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 43 f * divisorSum ys - 2 * (45 * 29^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 43 f * divisorSum ys - 2 * (45 * 29^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 43 f * divisorSum ys - 2 * (45 * 29^e * 43^f * number ys) :=
  solve_H1_pair (p := 29) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r43)
    (g := 40) (v_lo := 1) (r_len := 1) (minM := 56115) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 196) (n_cov := 46804) (last := 87) (L := [1, 3, 5, 9, 15, 29, 43, 45, 87]) (D := [129, 145, 215, 261, 387, 435, 645, 1247, 1305, 1935, 3741, 6235, 11223, 18705])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r43_pl.down norun_p29_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r43 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r43, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r43_36)

private theorem case_p29_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 47^f * number ys) < 78 * powerSum 29 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 47 f * divisorSum ys - 2 * (45 * 29^e * 47^f * number ys)) ≤ 45 * 29^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 47 f * divisorSum ys - 2 * (45 * 29^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 47 f * divisorSum ys - 2 * (45 * 29^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 47 f * divisorSum ys - 2 * (45 * 29^e * 47^f * number ys) :=
  solve_H1_pair (p := 29) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r47)
    (g := 123) (v_lo := 3) (r_len := 1) (minM := 61335) (mult := 8) (capB := 90000000000)
    (mr := 3) (k := 403) (n_cov := 50861) (last := 145) (L := [1, 3, 5, 9, 15, 29, 45, 47, 87, 141, 145]) (D := [235, 261, 423, 435, 705, 1305, 1363, 2115, 4089, 6815, 12267, 20445])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r47_pl.down norun_p29_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r47 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r47_36)

private theorem case_p29_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 53^f * number ys) < 78 * powerSum 29 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 53 f * divisorSum ys - 2 * (45 * 29^e * 53^f * number ys)) ≤ 45 * 29^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 53 f * divisorSum ys - 2 * (45 * 29^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 53 f * divisorSum ys - 2 * (45 * 29^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 53 f * divisorSum ys - 2 * (45 * 29^e * 53^f * number ys) :=
  solve_H1_pair (p := 29) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r53)
    (g := 40) (v_lo := 1) (r_len := 1) (minM := 69165) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 206) (n_cov := 57154) (last := 87) (L := [1, 3, 5, 9, 15, 29, 45, 53, 87]) (D := [145, 159, 261, 265, 435, 477, 795, 1305, 1537, 2385, 4611, 7685, 13833, 23055])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r53_pl.down norun_p29_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r53 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r53_36)

private theorem case_p29_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 59^f * number ys) < 78 * powerSum 29 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 59 f * divisorSum ys - 2 * (45 * 29^e * 59^f * number ys)) ≤ 45 * 29^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 59 f * divisorSum ys - 2 * (45 * 29^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 59 f * divisorSum ys - 2 * (45 * 29^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 59 f * divisorSum ys - 2 * (45 * 29^e * 59^f * number ys) :=
  solve_H1_pair (p := 29) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r59)
    (g := 85) (v_lo := 2) (r_len := 1) (minM := 76995) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 312) (n_cov := 63319) (last := 145) (L := [1, 3, 5, 9, 15, 29, 45, 59, 87, 145]) (D := [177, 261, 295, 435, 531, 885, 1305, 1711, 2655, 5133, 8555, 15399, 25665])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r59_pl.down norun_p29_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r59 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r59_36)

private theorem case_p29_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 61^f * number ys) < 78 * powerSum 29 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 61 f * divisorSum ys - 2 * (45 * 29^e * 61^f * number ys)) ≤ 45 * 29^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 61 f * divisorSum ys - 2 * (45 * 29^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 61 f * divisorSum ys - 2 * (45 * 29^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 61 f * divisorSum ys - 2 * (45 * 29^e * 61^f * number ys) :=
  solve_H1_pair (p := 29) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r61)
    (g := 40) (v_lo := 1) (r_len := 1) (minM := 79605) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 127) (n_cov := 65434) (last := 61) (L := [1, 3, 5, 9, 15, 29, 45, 61]) (D := [87, 145, 183, 261, 305, 435, 549, 915, 1305, 1769, 2745, 5307, 8845, 15921, 26535])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r61_pl.down norun_p29_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r61_36)

private theorem case_p29_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 67^f * number ys) < 78 * powerSum 29 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 67 f * divisorSum ys - 2 * (45 * 29^e * 67^f * number ys)) ≤ 45 * 29^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 67 f * divisorSum ys - 2 * (45 * 29^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 67 f * divisorSum ys - 2 * (45 * 29^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 67 f * divisorSum ys - 2 * (45 * 29^e * 67^f * number ys) :=
  solve_H1_pair (p := 29) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r67)
    (g := 40) (v_lo := 1) (r_len := 1) (minM := 87435) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 133) (n_cov := 71644) (last := 67) (L := [1, 3, 5, 9, 15, 29, 45, 67]) (D := [87, 145, 201, 261, 335, 435, 603, 1005, 1305, 1943, 3015, 5829, 9715, 17487, 29145])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r67_pl.down norun_p29_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r67_36)

private theorem case_p29_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 71^f * number ys) < 78 * powerSum 29 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 71 f * divisorSum ys - 2 * (45 * 29^e * 71^f * number ys)) ≤ 45 * 29^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 71 f * divisorSum ys - 2 * (45 * 29^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 71 f * divisorSum ys - 2 * (45 * 29^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 71 f * divisorSum ys - 2 * (45 * 29^e * 71^f * number ys) :=
  solve_H1_pair (p := 29) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r71)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 92655) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 342) (n_cov := 75757) (last := 145) (L := [1, 3, 5, 9, 15, 29, 45, 71, 87, 145]) (D := [213, 261, 355, 435, 639, 1065, 1305, 2059, 3195, 6177, 10295, 18531, 30885])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r71_pl.down norun_p29_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r71_36)

private theorem case_p29_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 73^f * number ys) < 78 * powerSum 29 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 73 f * divisorSum ys - 2 * (45 * 29^e * 73^f * number ys)) ≤ 45 * 29^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 73 f * divisorSum ys - 2 * (45 * 29^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 73 f * divisorSum ys - 2 * (45 * 29^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 73 f * divisorSum ys - 2 * (45 * 29^e * 73^f * number ys) :=
  solve_H1_pair (p := 29) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r73)
    (g := 113) (v_lo := 2) (r_len := 1) (minM := 95265) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 517) (n_cov := 77781) (last := 219) (L := [1, 3, 5, 9, 15, 29, 45, 73, 87, 145, 219]) (D := [261, 365, 435, 657, 1095, 1305, 2117, 3285, 6351, 10585, 19053, 31755])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r73_pl.down norun_p29_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r73_36)

private theorem case_p29_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 79^f * number ys) < 78 * powerSum 29 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 79 f * divisorSum ys - 2 * (45 * 29^e * 79^f * number ys)) ≤ 45 * 29^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 79 f * divisorSum ys - 2 * (45 * 29^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 79 f * divisorSum ys - 2 * (45 * 29^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 79 f * divisorSum ys - 2 * (45 * 29^e * 79^f * number ys) :=
  solve_H1_pair (p := 29) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r79)
    (g := 81) (v_lo := 2) (r_len := 1) (minM := 103095) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 336) (n_cov := 84023) (last := 145) (L := [1, 3, 5, 9, 15, 29, 45, 79, 87, 145]) (D := [237, 261, 395, 435, 711, 1185, 1305, 2291, 3555, 6873, 11455, 20619, 34365])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r79_pl.down norun_p29_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r79_36)

private theorem case_p29_r83 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 83^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 83^f * number ys) < 78 * powerSum 29 e * powerSum 83 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 83^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 83 f * divisorSum ys - 2 * (45 * 29^e * 83^f * number ys)) ≤ 45 * 29^e * 83^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 83 f * divisorSum ys - 2 * (45 * 29^e * 83^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 83 f * divisorSum ys - 2 * (45 * 29^e * 83^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 83^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 83 f * divisorSum ys - 2 * (45 * 29^e * 83^f * number ys) :=
  solve_H1_pair (p := 29) (r := 83) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r83)
    (g := 123) (v_lo := 2) (r_len := 1) (minM := 108315) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 547) (n_cov := 88121) (last := 249) (L := [1, 3, 5, 9, 15, 29, 45, 83, 87, 145, 249]) (D := [261, 415, 435, 747, 1245, 1305, 2407, 3735, 7221, 12035, 21663, 36105])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r83_pl.down norun_p29_r83_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r83 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p29_r83, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p29_r83_36)

private theorem case_p29_r89 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * 89^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * 89^f * number ys) < 78 * powerSum 29 e * powerSum 89 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * 89^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum 89 f * divisorSum ys - 2 * (45 * 29^e * 89^f * number ys)) ≤ 45 * 29^e * 89^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum 89 f * divisorSum ys - 2 * (45 * 29^e * 89^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum 89 f * divisorSum ys - 2 * (45 * 29^e * 89^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * 89^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum 89 f * divisorSum ys - 2 * (45 * 29^e * 89^f * number ys) :=
  solve_H1_pair (p := 29) (r := 89) (e := e) (f := f) (ys := ys) (gaps := gaps_p29_r89)
    (g := 216) (v_lo := 3) (r_len := 1) (minM := 116145) (mult := 8) (capB := 90000000000)
    (mr := 3) (k := 739) (n_cov := 94238) (last := 267) (L := [1, 3, 5, 9, 15, 29, 45, 87, 89, 145, 261, 267]) (D := [435, 445, 801, 1305, 1335, 2581, 4005, 7743, 12905, 23229, 38715])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p29_r89_pl.down norun_p29_r89_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29_r89 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 216 := by
        simp only [gaps_p29_r89, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p29_r89_36
      · subst hz6_0; exact cert_walk_p29_r89_216)

private theorem prime_p29 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 29 < r) (hr_lt : r < 90)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 29^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 29^e * r^f * number ys) < 78 * powerSum 29 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 29^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 29 e * powerSum r f * divisorSum ys - 2 * (45 * 29^e * r^f * number ys)) ≤ 45 * 29^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 29 e * powerSum r f * divisorSum ys - 2 * (45 * 29^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 29 e * powerSum r f * divisorSum ys - 2 * (45 * 29^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 29^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 29 e * powerSum r f * divisorSum ys - 2 * (45 * 29^e * r^f * number ys) := by
  have hr_mem : r ∈ ([31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
    have hchk : ∀ x < 90, 29 < x → x.Prime → x ∈ ([31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p29_r31 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p29_r37 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p29_r41 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p29_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p29_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p29_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p29_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p29_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_7 with rfl | hr_m_8
  · exact case_p29_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_8 with rfl | hr_m_9
  · exact case_p29_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_9 with rfl | hr_m_10
  · exact case_p29_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_10 with rfl | hr_m_11
  · exact case_p29_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_11 with rfl | hr_m_12
  · exact case_p29_r83 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_12; exact case_p29_r89 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p31_r37 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (37 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 37^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 37^f * number ys) < 78 * powerSum 31 e * powerSum 37 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 37^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 37 f * divisorSum ys - 2 * (45 * 31^e * 37^f * number ys)) ≤ 45 * 31^e * 37^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 37 f * divisorSum ys - 2 * (45 * 31^e * 37^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 37 f * divisorSum ys - 2 * (45 * 31^e * 37^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 37^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 37 f * divisorSum ys - 2 * (45 * 31^e * 37^f * number ys) :=
  solve_H1_pair (p := 31) (r := 37) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r37)
    (g := 26) (v_lo := 1) (r_len := 1) (minM := 51615) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 74) (n_cov := 43206) (last := 37) (L := [1, 3, 5, 9, 15, 31, 37]) (D := [45, 93, 111, 155, 185, 279, 333, 465, 555, 1147, 1395, 1665, 3441, 5735, 10323, 17205])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r37_pl.down norun_p31_r37_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r37 (fun z hz h2 h3 => by simp only [gaps_p31_r37, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p31_r41 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 41^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 41^f * number ys) < 78 * powerSum 31 e * powerSum 41 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 41^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 41 f * divisorSum ys - 2 * (45 * 31^e * 41^f * number ys)) ≤ 45 * 31^e * 41^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 41 f * divisorSum ys - 2 * (45 * 31^e * 41^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 41 f * divisorSum ys - 2 * (45 * 31^e * 41^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 41^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 41 f * divisorSum ys - 2 * (45 * 31^e * 41^f * number ys) :=
  solve_H1_pair (p := 31) (r := 41) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r41)
    (g := 83) (v_lo := 2) (r_len := 1) (minM := 57195) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 282) (n_cov := 47553) (last := 123) (L := [1, 3, 5, 9, 15, 31, 41, 45, 93, 123]) (D := [155, 205, 279, 369, 465, 615, 1271, 1395, 1845, 3813, 6355, 11439, 19065])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r41_pl.down norun_p31_r41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r41 (fun z hz h2 h3 => by simp only [gaps_p31_r41, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem case_p31_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 43^f * number ys) < 78 * powerSum 31 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 43 f * divisorSum ys - 2 * (45 * 31^e * 43^f * number ys)) ≤ 45 * 31^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 43 f * divisorSum ys - 2 * (45 * 31^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 43 f * divisorSum ys - 2 * (45 * 31^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 43 f * divisorSum ys - 2 * (45 * 31^e * 43^f * number ys) :=
  solve_H1_pair (p := 31) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r43)
    (g := 42) (v_lo := 1) (r_len := 1) (minM := 59985) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 202) (n_cov := 49796) (last := 93) (L := [1, 3, 5, 9, 15, 31, 43, 45, 93]) (D := [129, 155, 215, 279, 387, 465, 645, 1333, 1395, 1935, 3999, 6665, 11997, 19995])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r43_pl.down norun_p31_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r43 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r43, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r43_42)

private theorem case_p31_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 47^f * number ys) < 78 * powerSum 31 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 47 f * divisorSum ys - 2 * (45 * 31^e * 47^f * number ys)) ≤ 45 * 31^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 47 f * divisorSum ys - 2 * (45 * 31^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 47 f * divisorSum ys - 2 * (45 * 31^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 47 f * divisorSum ys - 2 * (45 * 31^e * 47^f * number ys) :=
  solve_H1_pair (p := 31) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r47)
    (g := 42) (v_lo := 1) (r_len := 1) (minM := 65565) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 206) (n_cov := 54200) (last := 93) (L := [1, 3, 5, 9, 15, 31, 45, 47, 93]) (D := [141, 155, 235, 279, 423, 465, 705, 1395, 1457, 2115, 4371, 7285, 13113, 21855])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r47_pl.down norun_p31_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r47 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r47_42)

private theorem case_p31_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 53^f * number ys) < 78 * powerSum 31 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 53 f * divisorSum ys - 2 * (45 * 31^e * 53^f * number ys)) ≤ 45 * 31^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 53 f * divisorSum ys - 2 * (45 * 31^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 53 f * divisorSum ys - 2 * (45 * 31^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 53 f * divisorSum ys - 2 * (45 * 31^e * 53^f * number ys) :=
  solve_H1_pair (p := 31) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r53)
    (g := 42) (v_lo := 1) (r_len := 1) (minM := 73935) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 212) (n_cov := 60806) (last := 93) (L := [1, 3, 5, 9, 15, 31, 45, 53, 93]) (D := [155, 159, 265, 279, 465, 477, 795, 1395, 1643, 2385, 4929, 8215, 14787, 24645])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r53_pl.down norun_p31_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r53 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r53_42)

private theorem case_p31_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 59^f * number ys) < 78 * powerSum 31 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 59 f * divisorSum ys - 2 * (45 * 31^e * 59^f * number ys)) ≤ 45 * 31^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 59 f * divisorSum ys - 2 * (45 * 31^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 59 f * divisorSum ys - 2 * (45 * 31^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 59 f * divisorSum ys - 2 * (45 * 31^e * 59^f * number ys) :=
  solve_H1_pair (p := 31) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r59)
    (g := 42) (v_lo := 1) (r_len := 1) (minM := 82305) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 218) (n_cov := 67412) (last := 93) (L := [1, 3, 5, 9, 15, 31, 45, 59, 93]) (D := [155, 177, 279, 295, 465, 531, 885, 1395, 1829, 2655, 5487, 9145, 16461, 27435])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r59_pl.down norun_p31_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r59 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r59_42)

private theorem case_p31_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 61^f * number ys) < 78 * powerSum 31 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 61 f * divisorSum ys - 2 * (45 * 31^e * 61^f * number ys)) ≤ 45 * 31^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 61 f * divisorSum ys - 2 * (45 * 31^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 61 f * divisorSum ys - 2 * (45 * 31^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 61 f * divisorSum ys - 2 * (45 * 31^e * 61^f * number ys) :=
  solve_H1_pair (p := 31) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r61)
    (g := 87) (v_lo := 2) (r_len := 1) (minM := 85095) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 330) (n_cov := 69569) (last := 155) (L := [1, 3, 5, 9, 15, 31, 45, 61, 93, 155]) (D := [183, 279, 305, 465, 549, 915, 1395, 1891, 2745, 5673, 9455, 17019, 28365])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r61_pl.down norun_p31_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r61 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r61_42)

private theorem case_p31_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 67^f * number ys) < 78 * powerSum 31 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 67 f * divisorSum ys - 2 * (45 * 31^e * 67^f * number ys)) ≤ 45 * 31^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 67 f * divisorSum ys - 2 * (45 * 31^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 67 f * divisorSum ys - 2 * (45 * 31^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 67 f * divisorSum ys - 2 * (45 * 31^e * 67^f * number ys) :=
  solve_H1_pair (p := 31) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r67)
    (g := 42) (v_lo := 1) (r_len := 1) (minM := 93465) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 226) (n_cov := 76220) (last := 93) (L := [1, 3, 5, 9, 15, 31, 45, 67, 93]) (D := [155, 201, 279, 335, 465, 603, 1005, 1395, 2077, 3015, 6231, 10385, 18693, 31155])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r67_pl.down norun_p31_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r67 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r67_42)

private theorem case_p31_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 71^f * number ys) < 78 * powerSum 31 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 71 f * divisorSum ys - 2 * (45 * 31^e * 71^f * number ys)) ≤ 45 * 31^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 71 f * divisorSum ys - 2 * (45 * 31^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 71 f * divisorSum ys - 2 * (45 * 31^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 71 f * divisorSum ys - 2 * (45 * 31^e * 71^f * number ys) :=
  solve_H1_pair (p := 31) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r71)
    (g := 67) (v_lo := 1) (r_len := 1) (minM := 99045) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 360) (n_cov := 80599) (last := 155) (L := [1, 3, 5, 9, 15, 31, 45, 71, 93, 155]) (D := [213, 279, 355, 465, 639, 1065, 1395, 2201, 3195, 6603, 11005, 19809, 33015])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r71_pl.down norun_p31_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r71 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r71_42)

private theorem case_p31_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 73^f * number ys) < 78 * powerSum 31 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 73 f * divisorSum ys - 2 * (45 * 31^e * 73^f * number ys)) ≤ 45 * 31^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 73 f * divisorSum ys - 2 * (45 * 31^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 73 f * divisorSum ys - 2 * (45 * 31^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 73 f * divisorSum ys - 2 * (45 * 31^e * 73^f * number ys) :=
  solve_H1_pair (p := 31) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r73)
    (g := 115) (v_lo := 2) (r_len := 1) (minM := 101835) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 533) (n_cov := 82753) (last := 219) (L := [1, 3, 5, 9, 15, 31, 45, 73, 93, 155, 219]) (D := [279, 365, 465, 657, 1095, 1395, 2263, 3285, 6789, 11315, 20367, 33945])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r73_pl.down norun_p31_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r73 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r73_42)

private theorem case_p31_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 79^f * number ys) < 78 * powerSum 31 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 79 f * divisorSum ys - 2 * (45 * 31^e * 79^f * number ys)) ≤ 45 * 31^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 79 f * divisorSum ys - 2 * (45 * 31^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 79 f * divisorSum ys - 2 * (45 * 31^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 79 f * divisorSum ys - 2 * (45 * 31^e * 79^f * number ys) :=
  solve_H1_pair (p := 31) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r79)
    (g := 71) (v_lo := 1) (r_len := 1) (minM := 110205) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 364) (n_cov := 89403) (last := 155) (L := [1, 3, 5, 9, 15, 31, 45, 79, 93, 155]) (D := [237, 279, 395, 465, 711, 1185, 1395, 2449, 3555, 7347, 12245, 22041, 36735])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r79_pl.down norun_p31_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r79 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r79_42)

private theorem case_p31_r83 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 83^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 83^f * number ys) < 78 * powerSum 31 e * powerSum 83 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 83^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 83 f * divisorSum ys - 2 * (45 * 31^e * 83^f * number ys)) ≤ 45 * 31^e * 83^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 83 f * divisorSum ys - 2 * (45 * 31^e * 83^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 83 f * divisorSum ys - 2 * (45 * 31^e * 83^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 83^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 83 f * divisorSum ys - 2 * (45 * 31^e * 83^f * number ys) :=
  solve_H1_pair (p := 31) (r := 83) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r83)
    (g := 71) (v_lo := 1) (r_len := 1) (minM := 115785) (mult := 5) (capB := 71000000000)
    (mr := 3) (k := 368) (n_cov := 93807) (last := 155) (L := [1, 3, 5, 9, 15, 31, 45, 83, 93, 155]) (D := [249, 279, 415, 465, 747, 1245, 1395, 2573, 3735, 7719, 12865, 23157, 38595])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r83_pl.down norun_p31_r83_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r83 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r83, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r83_42)

private theorem case_p31_r89 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * 89^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * 89^f * number ys) < 78 * powerSum 31 e * powerSum 89 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * 89^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum 89 f * divisorSum ys - 2 * (45 * 31^e * 89^f * number ys)) ≤ 45 * 31^e * 89^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum 89 f * divisorSum ys - 2 * (45 * 31^e * 89^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum 89 f * divisorSum ys - 2 * (45 * 31^e * 89^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * 89^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum 89 f * divisorSum ys - 2 * (45 * 31^e * 89^f * number ys) :=
  solve_H1_pair (p := 31) (r := 89) (e := e) (f := f) (ys := ys) (gaps := gaps_p31_r89)
    (g := 131) (v_lo := 2) (r_len := 1) (minM := 124155) (mult := 6) (capB := 78000000000)
    (mr := 3) (k := 581) (n_cov := 100353) (last := 267) (L := [1, 3, 5, 9, 15, 31, 45, 89, 93, 155, 267]) (D := [279, 445, 465, 801, 1335, 1395, 2759, 4005, 8277, 13795, 24831, 41385])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p31_r89_pl.down norun_p31_r89_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31_r89 (fun z hz h2 h3 => by
      have hz6 : z = 42 := by
        simp only [gaps_p31_r89, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p31_r89_42)

private theorem prime_p31 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 31 < r) (hr_lt : r < 90)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 31^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 31^e * r^f * number ys) < 78 * powerSum 31 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 31^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 31 e * powerSum r f * divisorSum ys - 2 * (45 * 31^e * r^f * number ys)) ≤ 45 * 31^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 31 e * powerSum r f * divisorSum ys - 2 * (45 * 31^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 31 e * powerSum r f * divisorSum ys - 2 * (45 * 31^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 31^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 31 e * powerSum r f * divisorSum ys - 2 * (45 * 31^e * r^f * number ys) := by
  have hr_mem : r ∈ ([37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
    have hchk : ∀ x < 90, 31 < x → x.Prime → x ∈ ([37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p31_r37 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p31_r41 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p31_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p31_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p31_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p31_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p31_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p31_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_7 with rfl | hr_m_8
  · exact case_p31_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_8 with rfl | hr_m_9
  · exact case_p31_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_9 with rfl | hr_m_10
  · exact case_p31_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_10 with rfl | hr_m_11
  · exact case_p31_r83 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_11; exact case_p31_r89 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p37_r41 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 41^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 41^f * number ys) < 78 * powerSum 37 e * powerSum 41 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 41^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 41 f * divisorSum ys - 2 * (45 * 37^e * 41^f * number ys)) ≤ 45 * 37^e * 41^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 41 f * divisorSum ys - 2 * (45 * 37^e * 41^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 41 f * divisorSum ys - 2 * (45 * 37^e * 41^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 41^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 41 f * divisorSum ys - 2 * (45 * 37^e * 41^f * number ys) :=
  solve_H1_pair (p := 37) (r := 41) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r41)
    (g := 145) (v_lo := 4) (r_len := 3) (minM := 68265) (mult := 12) (capB := 110000000000)
    (mr := 3) (k := 429) (n_cov := 56077) (last := 185) (L := [1, 3, 5, 9, 15, 37, 41, 45, 111, 123, 185]) (D := [205, 333, 369, 555, 615, 1517, 1665, 1845, 4551, 7585, 13653, 22755])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r41_pl.down norun_p37_r41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r41 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p37_r41, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p37_r41_36)

private theorem case_p37_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 43^f * number ys) < 78 * powerSum 37 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 43 f * divisorSum ys - 2 * (45 * 37^e * 43^f * number ys)) ≤ 45 * 37^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 43 f * divisorSum ys - 2 * (45 * 37^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 43 f * divisorSum ys - 2 * (45 * 37^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 43 f * divisorSum ys - 2 * (45 * 37^e * 43^f * number ys) :=
  solve_H1_pair (p := 37) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r43)
    (g := 122) (v_lo := 3) (r_len := 3) (minM := 71595) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 460) (n_cov := 58698) (last := 185) (L := [1, 3, 5, 9, 15, 37, 43, 45, 111, 129, 185]) (D := [215, 333, 387, 555, 645, 1591, 1665, 1935, 4773, 7955, 14319, 23865])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r43_pl.down norun_p37_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r43 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p37_r43, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p37_r43_36)

private theorem case_p37_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 47^f * number ys) < 78 * powerSum 37 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 47 f * divisorSum ys - 2 * (45 * 37^e * 47^f * number ys)) ≤ 45 * 37^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 47 f * divisorSum ys - 2 * (45 * 37^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 47 f * divisorSum ys - 2 * (45 * 37^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 47 f * divisorSum ys - 2 * (45 * 37^e * 47^f * number ys) :=
  solve_H1_pair (p := 37) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r47)
    (g := 118) (v_lo := 3) (r_len := 3) (minM := 78255) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 480) (n_cov := 63898) (last := 185) (L := [1, 3, 5, 9, 15, 37, 45, 47, 111, 141, 185]) (D := [235, 333, 423, 555, 705, 1665, 1739, 2115, 5217, 8695, 15651, 26085])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r47_pl.down norun_p37_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r47 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p37_r47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p37_r47_36)

private theorem case_p37_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 53^f * number ys) < 78 * powerSum 37 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 53 f * divisorSum ys - 2 * (45 * 37^e * 53^f * number ys)) ≤ 45 * 37^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 53 f * divisorSum ys - 2 * (45 * 37^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 53 f * divisorSum ys - 2 * (45 * 37^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 53 f * divisorSum ys - 2 * (45 * 37^e * 53^f * number ys) :=
  solve_H1_pair (p := 37) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r53)
    (g := 146) (v_lo := 3) (r_len := 3) (minM := 88245) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 476) (n_cov := 71664) (last := 185) (L := [1, 3, 5, 9, 15, 37, 45, 53, 111, 159, 185]) (D := [265, 333, 477, 555, 795, 1665, 1961, 2385, 5883, 9805, 17649, 29415])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r53_pl.down norun_p37_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r53 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 84 := by
        simp only [gaps_p37_r53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p37_r53_36
      · subst hz6_0; exact cert_walk_p37_r53_84)

private theorem case_p37_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 59^f * number ys) < 78 * powerSum 37 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 59 f * divisorSum ys - 2 * (45 * 37^e * 59^f * number ys)) ≤ 45 * 37^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 59 f * divisorSum ys - 2 * (45 * 37^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 59 f * divisorSum ys - 2 * (45 * 37^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 59 f * divisorSum ys - 2 * (45 * 37^e * 59^f * number ys) :=
  solve_H1_pair (p := 37) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r59)
    (g := 93) (v_lo := 2) (r_len := 3) (minM := 98235) (mult := 9) (capB := 95000000000)
    (mr := 3) (k := 368) (n_cov := 79511) (last := 177) (L := [1, 3, 5, 9, 15, 37, 45, 59, 111, 177]) (D := [185, 295, 333, 531, 555, 885, 1665, 2183, 2655, 6549, 10915, 19647, 32745])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r59_pl.down norun_p37_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r59 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p37_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p37_r59_36)

private theorem case_p37_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 61^f * number ys) < 78 * powerSum 37 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 61 f * divisorSum ys - 2 * (45 * 37^e * 61^f * number ys)) ≤ 45 * 37^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 61 f * divisorSum ys - 2 * (45 * 37^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 61 f * divisorSum ys - 2 * (45 * 37^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 61 f * divisorSum ys - 2 * (45 * 37^e * 61^f * number ys) :=
  solve_H1_pair (p := 37) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r61)
    (g := 150) (v_lo := 3) (r_len := 3) (minM := 101565) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 504) (n_cov := 82052) (last := 185) (L := [1, 3, 5, 9, 15, 37, 45, 61, 111, 183, 185]) (D := [305, 333, 549, 555, 915, 1665, 2257, 2745, 6771, 11285, 20313, 33855])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r61_pl.down norun_p37_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 150 := by
        simp only [gaps_p37_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p37_r61_36
      · subst hz6_0; exact cert_walk_p37_r61_150)

private theorem case_p37_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 67^f * number ys) < 78 * powerSum 37 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 67 f * divisorSum ys - 2 * (45 * 37^e * 67^f * number ys)) ≤ 45 * 37^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 67 f * divisorSum ys - 2 * (45 * 37^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 67 f * divisorSum ys - 2 * (45 * 37^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 67 f * divisorSum ys - 2 * (45 * 37^e * 67^f * number ys) :=
  solve_H1_pair (p := 37) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r67)
    (g := 147) (v_lo := 3) (r_len := 3) (minM := 111555) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 531) (n_cov := 89849) (last := 201) (L := [1, 3, 5, 9, 15, 37, 45, 67, 111, 185, 201]) (D := [333, 335, 555, 603, 1005, 1665, 2479, 3015, 7437, 12395, 22311, 37185])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r67_pl.down norun_p37_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p37_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p37_r67_36)

private theorem case_p37_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 71^f * number ys) < 78 * powerSum 37 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 71 f * divisorSum ys - 2 * (45 * 37^e * 71^f * number ys)) ≤ 45 * 37^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 71 f * divisorSum ys - 2 * (45 * 37^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 71 f * divisorSum ys - 2 * (45 * 37^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 71 f * divisorSum ys - 2 * (45 * 37^e * 71^f * number ys) :=
  solve_H1_pair (p := 37) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r71)
    (g := 155) (v_lo := 3) (r_len := 3) (minM := 118215) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 539) (n_cov := 95037) (last := 213) (L := [1, 3, 5, 9, 15, 37, 45, 71, 111, 185, 213]) (D := [333, 355, 555, 639, 1065, 1665, 2627, 3195, 7881, 13135, 23643, 39405])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r71_pl.down norun_p37_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 150 := by
        simp only [gaps_p37_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p37_r71_36
      · subst hz6_0; exact cert_walk_p37_r71_150)

private theorem case_p37_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 73^f * number ys) < 78 * powerSum 37 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 73 f * divisorSum ys - 2 * (45 * 37^e * 73^f * number ys)) ≤ 45 * 37^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 73 f * divisorSum ys - 2 * (45 * 37^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 73 f * divisorSum ys - 2 * (45 * 37^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 73 f * divisorSum ys - 2 * (45 * 37^e * 73^f * number ys) :=
  solve_H1_pair (p := 37) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r73)
    (g := 108) (v_lo := 2) (r_len := 3) (minM := 121545) (mult := 9) (capB := 95000000000)
    (mr := 3) (k := 594) (n_cov := 97682) (last := 219) (L := [1, 3, 5, 9, 15, 37, 45, 73, 111, 185, 219]) (D := [333, 365, 555, 657, 1095, 1665, 2701, 3285, 8103, 13505, 24309, 40515])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r73_pl.down norun_p37_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 84 ∨ z = 108 := by
        simp only [gaps_p37_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p37_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p37_r73_84
      · subst hz6_1; exact cert_walk_p37_r73_108)

private theorem case_p37_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 79^f * number ys) < 78 * powerSum 37 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 79 f * divisorSum ys - 2 * (45 * 37^e * 79^f * number ys)) ≤ 45 * 37^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 79 f * divisorSum ys - 2 * (45 * 37^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 79 f * divisorSum ys - 2 * (45 * 37^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 79 f * divisorSum ys - 2 * (45 * 37^e * 79^f * number ys) :=
  solve_H1_pair (p := 37) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r79)
    (g := 229) (v_lo := 3) (r_len := 3) (minM := 131535) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 830) (n_cov := 105355) (last := 333) (L := [1, 3, 5, 9, 15, 37, 45, 79, 111, 185, 237, 333]) (D := [395, 555, 711, 1185, 1665, 2923, 3555, 8769, 14615, 26307, 43845])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r79_pl.down norun_p37_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 150 ∨ z = 192 := by
        simp only [gaps_p37_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p37_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p37_r79_150
      · subst hz6_1; exact cert_walk_p37_r79_192)

private theorem case_p37_r83 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 83^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 83^f * number ys) < 78 * powerSum 37 e * powerSum 83 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 83^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 83 f * divisorSum ys - 2 * (45 * 37^e * 83^f * number ys)) ≤ 45 * 37^e * 83^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 83 f * divisorSum ys - 2 * (45 * 37^e * 83^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 83 f * divisorSum ys - 2 * (45 * 37^e * 83^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 83^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 83 f * divisorSum ys - 2 * (45 * 37^e * 83^f * number ys) :=
  solve_H1_pair (p := 37) (r := 83) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r83)
    (g := 229) (v_lo := 3) (r_len := 3) (minM := 138195) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 846) (n_cov := 110551) (last := 333) (L := [1, 3, 5, 9, 15, 37, 45, 83, 111, 185, 249, 333]) (D := [415, 555, 747, 1245, 1665, 3071, 3735, 9213, 15355, 27639, 46065])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r83_pl.down norun_p37_r83_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r83 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p37_r83, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p37_r83_36)

private theorem case_p37_r89 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * 89^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * 89^f * number ys) < 78 * powerSum 37 e * powerSum 89 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * 89^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum 89 f * divisorSum ys - 2 * (45 * 37^e * 89^f * number ys)) ≤ 45 * 37^e * 89^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum 89 f * divisorSum ys - 2 * (45 * 37^e * 89^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum 89 f * divisorSum ys - 2 * (45 * 37^e * 89^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * 89^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum 89 f * divisorSum ys - 2 * (45 * 37^e * 89^f * number ys) :=
  solve_H1_pair (p := 37) (r := 89) (e := e) (f := f) (ys := ys) (gaps := gaps_p37_r89)
    (g := 182) (v_lo := 3) (r_len := 3) (minM := 148185) (mult := 11) (capB := 105000000000)
    (mr := 3) (k := 584) (n_cov := 118392) (last := 267) (L := [1, 3, 5, 9, 15, 37, 45, 89, 111, 185, 267]) (D := [333, 445, 555, 801, 1335, 1665, 3293, 4005, 9879, 16465, 29637, 49395])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p37_r89_pl.down norun_p37_r89_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37_r89 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 84 := by
        simp only [gaps_p37_r89, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p37_r89_36
      · subst hz6_0; exact cert_walk_p37_r89_84)

private theorem prime_p37 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 37 < r) (hr_lt : r < 90)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 37^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 37^e * r^f * number ys) < 78 * powerSum 37 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 37^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 37 e * powerSum r f * divisorSum ys - 2 * (45 * 37^e * r^f * number ys)) ≤ 45 * 37^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 37 e * powerSum r f * divisorSum ys - 2 * (45 * 37^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 37 e * powerSum r f * divisorSum ys - 2 * (45 * 37^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 37^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 37 e * powerSum r f * divisorSum ys - 2 * (45 * 37^e * r^f * number ys) := by
  have hr_mem : r ∈ ([41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
    have hchk : ∀ x < 90, 37 < x → x.Prime → x ∈ ([41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p37_r41 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p37_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p37_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p37_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p37_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p37_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p37_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p37_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_7 with rfl | hr_m_8
  · exact case_p37_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_8 with rfl | hr_m_9
  · exact case_p37_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_9 with rfl | hr_m_10
  · exact case_p37_r83 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_10; exact case_p37_r89 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p41_r43 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 43^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 43^f * number ys) < 78 * powerSum 41 e * powerSum 43 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 43^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 43 f * divisorSum ys - 2 * (45 * 41^e * 43^f * number ys)) ≤ 45 * 41^e * 43^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 43 f * divisorSum ys - 2 * (45 * 41^e * 43^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 43 f * divisorSum ys - 2 * (45 * 41^e * 43^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 43^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 43 f * divisorSum ys - 2 * (45 * 41^e * 43^f * number ys) :=
  solve_H1_pair (p := 41) (r := 43) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r43)
    (g := 163) (v_lo := 4) (r_len := 7) (minM := 79335) (mult := 18) (capB := 135000000000)
    (mr := 3) (k := 455) (n_cov := 64645) (last := 205) (L := [1, 3, 5, 9, 15, 41, 43, 45, 123, 129, 205]) (D := [215, 369, 387, 615, 645, 1763, 1845, 1935, 5289, 8815, 15867, 26445])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r43_pl.down norun_p41_r43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r43 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p41_r43, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p41_r43_36)

private theorem case_p41_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 47^f * number ys) < 78 * powerSum 41 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 47 f * divisorSum ys - 2 * (45 * 41^e * 47^f * number ys)) ≤ 45 * 41^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 47 f * divisorSum ys - 2 * (45 * 41^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 47 f * divisorSum ys - 2 * (45 * 41^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 47 f * divisorSum ys - 2 * (45 * 41^e * 47^f * number ys) :=
  solve_H1_pair (p := 41) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r47)
    (g := 130) (v_lo := 3) (r_len := 7) (minM := 86715) (mult := 17) (capB := 131000000000)
    (mr := 3) (k := 504) (n_cov := 70402) (last := 205) (L := [1, 3, 5, 9, 15, 41, 45, 47, 123, 141, 205]) (D := [235, 369, 423, 615, 705, 1845, 1927, 2115, 5781, 9635, 17343, 28905])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r47_pl.down norun_p41_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r47 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 84 := by
        simp only [gaps_p41_r47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p41_r47_36
      · subst hz6_0; exact cert_walk_p41_r47_84)

private theorem case_p41_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 53^f * number ys) < 78 * powerSum 41 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 53 f * divisorSum ys - 2 * (45 * 41^e * 53^f * number ys)) ≤ 45 * 41^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 53 f * divisorSum ys - 2 * (45 * 41^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 53 f * divisorSum ys - 2 * (45 * 41^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 53 f * divisorSum ys - 2 * (45 * 41^e * 53^f * number ys) :=
  solve_H1_pair (p := 41) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r53)
    (g := 243) (v_lo := 5) (r_len := 7) (minM := 97785) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 680) (n_cov := 78875) (last := 265) (L := [1, 3, 5, 9, 15, 41, 45, 53, 123, 159, 205, 265]) (D := [369, 477, 615, 795, 1845, 2173, 2385, 6519, 10865, 19557, 32595])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r53_pl.down norun_p41_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r53 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 84 ∨ z = 120 := by
        simp only [gaps_p41_r53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p41_r53_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p41_r53_84
      · subst hz6_1; exact cert_walk_p41_r53_120)

private theorem case_p41_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 59^f * number ys) < 78 * powerSum 41 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 59 f * divisorSum ys - 2 * (45 * 41^e * 59^f * number ys)) ≤ 45 * 41^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 59 f * divisorSum ys - 2 * (45 * 41^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 59 f * divisorSum ys - 2 * (45 * 41^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 59 f * divisorSum ys - 2 * (45 * 41^e * 59^f * number ys) :=
  solve_H1_pair (p := 41) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r59)
    (g := 216) (v_lo := 4) (r_len := 7) (minM := 108855) (mult := 18) (capB := 135000000000)
    (mr := 3) (k := 761) (n_cov := 87488) (last := 295) (L := [1, 3, 5, 9, 15, 41, 45, 59, 123, 177, 205, 295]) (D := [369, 531, 615, 885, 1845, 2419, 2655, 7257, 12095, 21771, 36285])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r59_pl.down norun_p41_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r59 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 216 := by
        simp only [gaps_p41_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p41_r59_36
      · subst hz6_0; exact cert_walk_p41_r59_216)

private theorem case_p41_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 61^f * number ys) < 78 * powerSum 41 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 61 f * divisorSum ys - 2 * (45 * 41^e * 61^f * number ys)) ≤ 45 * 41^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 61 f * divisorSum ys - 2 * (45 * 41^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 61 f * divisorSum ys - 2 * (45 * 41^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 61 f * divisorSum ys - 2 * (45 * 41^e * 61^f * number ys) :=
  solve_H1_pair (p := 41) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r61)
    (g := 158) (v_lo := 3) (r_len := 7) (minM := 112545) (mult := 17) (capB := 131000000000)
    (mr := 3) (k := 532) (n_cov := 90408) (last := 205) (L := [1, 3, 5, 9, 15, 41, 45, 61, 123, 183, 205]) (D := [305, 369, 549, 615, 915, 1845, 2501, 2745, 7503, 12505, 22509, 37515])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r61_pl.down norun_p41_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p41_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p41_r61_36)

private theorem case_p41_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 67^f * number ys) < 78 * powerSum 41 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 67 f * divisorSum ys - 2 * (45 * 41^e * 67^f * number ys)) ≤ 45 * 41^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 67 f * divisorSum ys - 2 * (45 * 41^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 67 f * divisorSum ys - 2 * (45 * 41^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 67 f * divisorSum ys - 2 * (45 * 41^e * 67^f * number ys) :=
  solve_H1_pair (p := 41) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r67)
    (g := 175) (v_lo := 3) (r_len := 7) (minM := 123615) (mult := 17) (capB := 131000000000)
    (mr := 3) (k := 539) (n_cov := 98977) (last := 205) (L := [1, 3, 5, 9, 15, 41, 45, 67, 123, 201, 205]) (D := [335, 369, 603, 615, 1005, 1845, 2747, 3015, 8241, 13735, 24723, 41205])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r67_pl.down norun_p41_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 := by
        simp only [gaps_p41_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz6; exact cert_walk_p41_r67_36)

private theorem case_p41_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 71^f * number ys) < 78 * powerSum 41 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 71 f * divisorSum ys - 2 * (45 * 41^e * 71^f * number ys)) ≤ 45 * 41^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 71 f * divisorSum ys - 2 * (45 * 41^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 71 f * divisorSum ys - 2 * (45 * 41^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 71 f * divisorSum ys - 2 * (45 * 41^e * 71^f * number ys) :=
  solve_H1_pair (p := 41) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r71)
    (g := 159) (v_lo := 3) (r_len := 7) (minM := 130995) (mult := 17) (capB := 131000000000)
    (mr := 3) (k := 571) (n_cov := 104717) (last := 213) (L := [1, 3, 5, 9, 15, 41, 45, 71, 123, 205, 213]) (D := [355, 369, 615, 639, 1065, 1845, 2911, 3195, 8733, 14555, 26199, 43665])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r71_pl.down norun_p41_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 108 := by
        simp only [gaps_p41_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p41_r71_36
      · subst hz6_0; exact cert_walk_p41_r71_108)

private theorem case_p41_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 73^f * number ys) < 78 * powerSum 41 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 73 f * divisorSum ys - 2 * (45 * 41^e * 73^f * number ys)) ≤ 45 * 41^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 73 f * divisorSum ys - 2 * (45 * 41^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 73 f * divisorSum ys - 2 * (45 * 41^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 73 f * divisorSum ys - 2 * (45 * 41^e * 73^f * number ys) :=
  solve_H1_pair (p := 41) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r73)
    (g := 207) (v_lo := 3) (r_len := 7) (minM := 134685) (mult := 17) (capB := 131000000000)
    (mr := 3) (k := 896) (n_cov := 107531) (last := 365) (L := [1, 3, 5, 9, 15, 41, 45, 73, 123, 205, 219, 365]) (D := [369, 615, 657, 1095, 1845, 2993, 3285, 8979, 14965, 26937, 44895])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r73_pl.down norun_p41_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 84 ∨ z = 108 := by
        simp only [gaps_p41_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p41_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p41_r73_84
      · subst hz6_1; exact cert_walk_p41_r73_108)

private theorem case_p41_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * 79^f * number ys) < 78 * powerSum 41 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum 79 f * divisorSum ys - 2 * (45 * 41^e * 79^f * number ys)) ≤ 45 * 41^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum 79 f * divisorSum ys - 2 * (45 * 41^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum 79 f * divisorSum ys - 2 * (45 * 41^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum 79 f * divisorSum ys - 2 * (45 * 41^e * 79^f * number ys) :=
  solve_H1_pair (p := 41) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p41_r79)
    (g := 204) (v_lo := 3) (r_len := 7) (minM := 145755) (mult := 17) (capB := 131000000000)
    (mr := 3) (k := 927) (n_cov := 116120) (last := 369) (L := [1, 3, 5, 9, 15, 41, 45, 79, 123, 205, 237, 369]) (D := [395, 615, 711, 1185, 1845, 3239, 3555, 9717, 16195, 29151, 48585])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p41_r79_pl.down norun_p41_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 162 ∨ z = 204 := by
        simp only [gaps_p41_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p41_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p41_r79_162
      · subst hz6_1; exact cert_walk_p41_r79_204)

private theorem prime_p41 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 41 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 41^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 41^e * r^f * number ys) < 78 * powerSum 41 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 41^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 41 e * powerSum r f * divisorSum ys - 2 * (45 * 41^e * r^f * number ys)) ≤ 45 * 41^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 41 e * powerSum r f * divisorSum ys - 2 * (45 * 41^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 41 e * powerSum r f * divisorSum ys - 2 * (45 * 41^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 41^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 41 e * powerSum r f * divisorSum ys - 2 * (45 * 41^e * r^f * number ys) := by
  have hr_mem : r ∈ ([43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 41 < x → x.Prime → x ∈ ([43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p41_r43 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p41_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p41_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p41_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p41_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p41_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p41_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_6 with rfl | hr_m_7
  · exact case_p41_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_7; exact case_p41_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p43_r47 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 47^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 47^f * number ys) < 78 * powerSum 43 e * powerSum 47 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 47^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 47 f * divisorSum ys - 2 * (45 * 43^e * 47^f * number ys)) ≤ 45 * 43^e * 47^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 47 f * divisorSum ys - 2 * (45 * 43^e * 47^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 47 f * divisorSum ys - 2 * (45 * 43^e * 47^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 47^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 47 f * divisorSum ys - 2 * (45 * 43^e * 47^f * number ys) :=
  solve_H1_pair (p := 43) (r := 47) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r47)
    (g := 131) (v_lo := 3) (r_len := 9) (minM := 90945) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 521) (n_cov := 73659) (last := 215) (L := [1, 3, 5, 9, 15, 43, 45, 47, 129, 141, 215]) (D := [235, 387, 423, 645, 705, 1935, 2021, 2115, 6063, 10105, 18189, 30315])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r47_pl.down norun_p43_r47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r47 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 84 ∨ z = 126 := by
        simp only [gaps_p43_r47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r47_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p43_r47_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p43_r47_84
      · subst hz6_2; exact cert_walk_p43_r47_126)

private theorem case_p43_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 53^f * number ys) < 78 * powerSum 43 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 53 f * divisorSum ys - 2 * (45 * 43^e * 53^f * number ys)) ≤ 45 * 43^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 53 f * divisorSum ys - 2 * (45 * 43^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 53 f * divisorSum ys - 2 * (45 * 43^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 53 f * divisorSum ys - 2 * (45 * 43^e * 53^f * number ys) :=
  solve_H1_pair (p := 43) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r53)
    (g := 140) (v_lo := 3) (r_len := 9) (minM := 102555) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 536) (n_cov := 82632) (last := 215) (L := [1, 3, 5, 9, 15, 43, 45, 53, 129, 159, 215]) (D := [265, 387, 477, 645, 795, 1935, 2279, 2385, 6837, 11395, 20511, 34185])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r53_pl.down norun_p43_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r53 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 84 ∨ z = 90 := by
        simp only [gaps_p43_r53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r53_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p43_r53_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p43_r53_84
      · subst hz6_2; exact cert_walk_p43_r53_90)

private theorem case_p43_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 59^f * number ys) < 78 * powerSum 43 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 59 f * divisorSum ys - 2 * (45 * 43^e * 59^f * number ys)) ≤ 45 * 43^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 59 f * divisorSum ys - 2 * (45 * 43^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 59 f * divisorSum ys - 2 * (45 * 43^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 59 f * divisorSum ys - 2 * (45 * 43^e * 59^f * number ys) :=
  solve_H1_pair (p := 43) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r59)
    (g := 214) (v_lo := 4) (r_len := 9) (minM := 114165) (mult := 21) (capB := 145000000000)
    (mr := 3) (k := 781) (n_cov := 91540) (last := 295) (L := [1, 3, 5, 9, 15, 43, 45, 59, 129, 177, 215, 295]) (D := [387, 531, 645, 885, 1935, 2537, 2655, 7611, 12685, 22833, 38055])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r59_pl.down norun_p43_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r59 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 := by
        simp only [gaps_p43_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r59_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p43_r59_42
      · subst hz6_1; exact cert_walk_p43_r59_90)

private theorem case_p43_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 61^f * number ys) < 78 * powerSum 43 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 61 f * divisorSum ys - 2 * (45 * 43^e * 61^f * number ys)) ≤ 45 * 43^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 61 f * divisorSum ys - 2 * (45 * 43^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 61 f * divisorSum ys - 2 * (45 * 43^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 61 f * divisorSum ys - 2 * (45 * 43^e * 61^f * number ys) :=
  solve_H1_pair (p := 43) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r61)
    (g := 171) (v_lo := 3) (r_len := 9) (minM := 118035) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 537) (n_cov := 94577) (last := 215) (L := [1, 3, 5, 9, 15, 43, 45, 61, 129, 183, 215]) (D := [305, 387, 549, 645, 915, 1935, 2623, 2745, 7869, 13115, 23607, 39345])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r61_pl.down norun_p43_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 := by
        simp only [gaps_p43_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r61_36
      · subst hz6_0; exact cert_walk_p43_r61_42)

private theorem case_p43_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 67^f * number ys) < 78 * powerSum 43 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 67 f * divisorSum ys - 2 * (45 * 43^e * 67^f * number ys)) ≤ 45 * 43^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 67 f * divisorSum ys - 2 * (45 * 43^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 67 f * divisorSum ys - 2 * (45 * 43^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 67 f * divisorSum ys - 2 * (45 * 43^e * 67^f * number ys) :=
  solve_H1_pair (p := 43) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r67)
    (g := 166) (v_lo := 3) (r_len := 9) (minM := 129645) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 566) (n_cov := 103564) (last := 215) (L := [1, 3, 5, 9, 15, 43, 45, 67, 129, 201, 215]) (D := [335, 387, 603, 645, 1005, 1935, 2881, 3015, 8643, 14405, 25929, 43215])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r67_pl.down norun_p43_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 := by
        simp only [gaps_p43_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r67_36
      · subst hz6_0; exact cert_walk_p43_r67_42)

private theorem case_p43_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 71^f * number ys) < 78 * powerSum 43 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 71 f * divisorSum ys - 2 * (45 * 43^e * 71^f * number ys)) ≤ 45 * 43^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 71 f * divisorSum ys - 2 * (45 * 43^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 71 f * divisorSum ys - 2 * (45 * 43^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 71 f * divisorSum ys - 2 * (45 * 43^e * 71^f * number ys) :=
  solve_H1_pair (p := 43) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r71)
    (g := 211) (v_lo := 3) (r_len := 9) (minM := 137385) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 892) (n_cov := 109507) (last := 355) (L := [1, 3, 5, 9, 15, 43, 45, 71, 129, 213, 215, 355]) (D := [387, 639, 645, 1065, 1935, 3053, 3195, 9159, 15265, 27477, 45795])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r71_pl.down norun_p43_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 := by
        simp only [gaps_p43_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r71_36
      · subst hz6_0; exact cert_walk_p43_r71_42)

private theorem case_p43_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 73^f * number ys) < 78 * powerSum 43 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 73 f * divisorSum ys - 2 * (45 * 43^e * 73^f * number ys)) ≤ 45 * 43^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 73 f * divisorSum ys - 2 * (45 * 43^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 73 f * divisorSum ys - 2 * (45 * 43^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 73 f * divisorSum ys - 2 * (45 * 43^e * 73^f * number ys) :=
  solve_H1_pair (p := 43) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r73)
    (g := 329) (v_lo := 5) (r_len := 9) (minM := 141255) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 792) (n_cov := 112383) (last := 365) (L := [1, 3, 5, 9, 15, 43, 45, 73, 129, 215, 219, 365]) (D := [387, 645, 657, 1095, 1935, 3139, 3285, 9417, 15695, 28251, 47085])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r73_pl.down norun_p43_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 84 ∨ z = 114 ∨ z = 168 := by
        simp only [gaps_p43_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p43_r73_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p43_r73_84
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p43_r73_114
      · subst hz6_3; exact cert_walk_p43_r73_168)

private theorem case_p43_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * 79^f * number ys) < 78 * powerSum 43 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum 79 f * divisorSum ys - 2 * (45 * 43^e * 79^f * number ys)) ≤ 45 * 43^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum 79 f * divisorSum ys - 2 * (45 * 43^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum 79 f * divisorSum ys - 2 * (45 * 43^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum 79 f * divisorSum ys - 2 * (45 * 43^e * 79^f * number ys) :=
  solve_H1_pair (p := 43) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p43_r79)
    (g := 210) (v_lo := 3) (r_len := 9) (minM := 152865) (mult := 20) (capB := 142000000000)
    (mr := 3) (k := 957) (n_cov := 121484) (last := 387) (L := [1, 3, 5, 9, 15, 43, 45, 79, 129, 215, 237, 387]) (D := [395, 645, 711, 1185, 1935, 3397, 3555, 10191, 16985, 30573, 50955])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p43_r79_pl.down norun_p43_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 ∨ z = 114 ∨ z = 210 := by
        simp only [gaps_p43_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p43_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p43_r79_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p43_r79_90
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p43_r79_114
      · subst hz6_3; exact cert_walk_p43_r79_210)

private theorem prime_p43 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 43 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 43^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 43^e * r^f * number ys) < 78 * powerSum 43 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 43^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 43 e * powerSum r f * divisorSum ys - 2 * (45 * 43^e * r^f * number ys)) ≤ 45 * 43^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 43 e * powerSum r f * divisorSum ys - 2 * (45 * 43^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 43 e * powerSum r f * divisorSum ys - 2 * (45 * 43^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 43^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 43 e * powerSum r f * divisorSum ys - 2 * (45 * 43^e * r^f * number ys) := by
  have hr_mem : r ∈ ([47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 43 < x → x.Prime → x ∈ ([47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p43_r47 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p43_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p43_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p43_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p43_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p43_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_5 with rfl | hr_m_6
  · exact case_p43_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_6; exact case_p43_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p47_r53 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 53^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 53^f * number ys) < 78 * powerSum 47 e * powerSum 53 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 53^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 53 f * divisorSum ys - 2 * (45 * 47^e * 53^f * number ys)) ≤ 45 * 47^e * 53^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 53 f * divisorSum ys - 2 * (45 * 47^e * 53^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 53 f * divisorSum ys - 2 * (45 * 47^e * 53^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 53^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 53 f * divisorSum ys - 2 * (45 * 47^e * 53^f * number ys) :=
  solve_H1_pair (p := 47) (r := 53) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r53)
    (g := 185) (v_lo := 4) (r_len := 11) (minM := 112095) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 792) (n_cov := 89895) (last := 265) (L := [1, 3, 5, 9, 15, 45, 47, 53, 141, 159, 235, 265]) (D := [423, 477, 705, 795, 2115, 2385, 2491, 7473, 12455, 22419, 37365])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r53_pl.down norun_p47_r53_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r53 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 84 ∨ z = 90 ∨ z = 138 := by
        simp only [gaps_p47_r53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r53_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p47_r53_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p47_r53_84
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p47_r53_90
      · subst hz6_3; exact cert_walk_p47_r53_138)

private theorem case_p47_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 59^f * number ys) < 78 * powerSum 47 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 59 f * divisorSum ys - 2 * (45 * 47^e * 59^f * number ys)) ≤ 45 * 47^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 59 f * divisorSum ys - 2 * (45 * 47^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 59 f * divisorSum ys - 2 * (45 * 47^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 59 f * divisorSum ys - 2 * (45 * 47^e * 59^f * number ys) :=
  solve_H1_pair (p := 47) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r59)
    (g := 148) (v_lo := 3) (r_len := 11) (minM := 124785) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 588) (n_cov := 99706) (last := 235) (L := [1, 3, 5, 9, 15, 45, 47, 59, 141, 177, 235]) (D := [295, 423, 531, 705, 885, 2115, 2655, 2773, 8319, 13865, 24957, 41595])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r59_pl.down norun_p47_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r59 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 := by
        simp only [gaps_p47_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r59_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p47_r59_42
      · subst hz6_1; exact cert_walk_p47_r59_90)

private theorem case_p47_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 61^f * number ys) < 78 * powerSum 47 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 61 f * divisorSum ys - 2 * (45 * 47^e * 61^f * number ys)) ≤ 45 * 47^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 61 f * divisorSum ys - 2 * (45 * 47^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 61 f * divisorSum ys - 2 * (45 * 47^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 61 f * divisorSum ys - 2 * (45 * 47^e * 61^f * number ys) :=
  solve_H1_pair (p := 47) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r61)
    (g := 224) (v_lo := 4) (r_len := 11) (minM := 129015) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 825) (n_cov := 102888) (last := 305) (L := [1, 3, 5, 9, 15, 45, 47, 61, 141, 183, 235, 305]) (D := [423, 549, 705, 915, 2115, 2745, 2867, 8601, 14335, 25803, 43005])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r61_pl.down norun_p47_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 := by
        simp only [gaps_p47_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r61_36
      · subst hz6_0; exact cert_walk_p47_r61_42)

private theorem case_p47_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 67^f * number ys) < 78 * powerSum 47 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 67 f * divisorSum ys - 2 * (45 * 47^e * 67^f * number ys)) ≤ 45 * 47^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 67 f * divisorSum ys - 2 * (45 * 47^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 67 f * divisorSum ys - 2 * (45 * 47^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 67 f * divisorSum ys - 2 * (45 * 47^e * 67^f * number ys) :=
  solve_H1_pair (p := 47) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r67)
    (g := 185) (v_lo := 3) (r_len := 11) (minM := 141705) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 583) (n_cov := 112701) (last := 235) (L := [1, 3, 5, 9, 15, 45, 47, 67, 141, 201, 235]) (D := [335, 423, 603, 705, 1005, 2115, 3015, 3149, 9447, 15745, 28341, 47235])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r67_pl.down norun_p47_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 := by
        simp only [gaps_p47_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r67_36
      · subst hz6_0; exact cert_walk_p47_r67_42)

private theorem case_p47_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 71^f * number ys) < 78 * powerSum 47 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 71 f * divisorSum ys - 2 * (45 * 47^e * 71^f * number ys)) ≤ 45 * 47^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 71 f * divisorSum ys - 2 * (45 * 47^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 71 f * divisorSum ys - 2 * (45 * 47^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 71 f * divisorSum ys - 2 * (45 * 47^e * 71^f * number ys) :=
  solve_H1_pair (p := 47) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r71)
    (g := 185) (v_lo := 3) (r_len := 11) (minM := 150165) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 599) (n_cov := 119217) (last := 235) (L := [1, 3, 5, 9, 15, 45, 47, 71, 141, 213, 235]) (D := [355, 423, 639, 705, 1065, 2115, 3195, 3337, 10011, 16685, 30033, 50055])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r71_pl.down norun_p47_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 114 := by
        simp only [gaps_p47_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r71_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p47_r71_42
      · subst hz6_1; exact cert_walk_p47_r71_114)

private theorem case_p47_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 73^f * number ys) < 78 * powerSum 47 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 73 f * divisorSum ys - 2 * (45 * 47^e * 73^f * number ys)) ≤ 45 * 47^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 73 f * divisorSum ys - 2 * (45 * 47^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 73 f * divisorSum ys - 2 * (45 * 47^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 73 f * divisorSum ys - 2 * (45 * 47^e * 73^f * number ys) :=
  solve_H1_pair (p := 47) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r73)
    (g := 176) (v_lo := 3) (r_len := 11) (minM := 154395) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 616) (n_cov := 122484) (last := 235) (L := [1, 3, 5, 9, 15, 45, 47, 73, 141, 219, 235]) (D := [365, 423, 657, 705, 1095, 2115, 3285, 3431, 10293, 17155, 30879, 51465])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r73_pl.down norun_p47_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 84 ∨ z = 114 := by
        simp only [gaps_p47_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p47_r73_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p47_r73_84
      · subst hz6_2; exact cert_walk_p47_r73_114)

private theorem case_p47_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * 79^f * number ys) < 78 * powerSum 47 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum 79 f * divisorSum ys - 2 * (45 * 47^e * 79^f * number ys)) ≤ 45 * 47^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum 79 f * divisorSum ys - 2 * (45 * 47^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum 79 f * divisorSum ys - 2 * (45 * 47^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum 79 f * divisorSum ys - 2 * (45 * 47^e * 79^f * number ys) :=
  solve_H1_pair (p := 47) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p47_r79)
    (g := 231) (v_lo := 3) (r_len := 11) (minM := 167085) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 980) (n_cov := 132203) (last := 395) (L := [1, 3, 5, 9, 15, 45, 47, 79, 141, 235, 237, 395]) (D := [423, 705, 711, 1185, 2115, 3555, 3713, 11139, 18565, 33417, 55695])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p47_r79_pl.down norun_p47_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 ∨ z = 114 ∨ z = 222 := by
        simp only [gaps_p47_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p47_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p47_r79_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p47_r79_90
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p47_r79_114
      · subst hz6_3; exact cert_walk_p47_r79_222)

private theorem prime_p47 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 47 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 47^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 47^e * r^f * number ys) < 78 * powerSum 47 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 47^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 47 e * powerSum r f * divisorSum ys - 2 * (45 * 47^e * r^f * number ys)) ≤ 45 * 47^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 47 e * powerSum r f * divisorSum ys - 2 * (45 * 47^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 47 e * powerSum r f * divisorSum ys - 2 * (45 * 47^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 47^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 47 e * powerSum r f * divisorSum ys - 2 * (45 * 47^e * r^f * number ys) := by
  have hr_mem : r ∈ ([53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 47 < x → x.Prime → x ∈ ([53, 59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p47_r53 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p47_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p47_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p47_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p47_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_4 with rfl | hr_m_5
  · exact case_p47_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_5; exact case_p47_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p53_r59 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * 59^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * 59^f * number ys) < 78 * powerSum 53 e * powerSum 59 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * 59^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum 59 f * divisorSum ys - 2 * (45 * 53^e * 59^f * number ys)) ≤ 45 * 53^e * 59^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum 59 f * divisorSum ys - 2 * (45 * 53^e * 59^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum 59 f * divisorSum ys - 2 * (45 * 53^e * 59^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * 59^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum 59 f * divisorSum ys - 2 * (45 * 53^e * 59^f * number ys) :=
  solve_H1_pair (p := 53) (r := 59) (e := e) (f := f) (ys := ys) (gaps := gaps_p53_r59)
    (g := 211) (v_lo := 4) (r_len := 11) (minM := 140715) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 579) (n_cov := 111793) (last := 265) (L := [1, 3, 5, 9, 15, 45, 53, 59, 159, 177, 265]) (D := [295, 477, 531, 795, 885, 2385, 2655, 3127, 9381, 15635, 28143, 46905])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p53_r59_pl.down norun_p53_r59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p53_r59 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 ∨ z = 96 ∨ z = 138 ∨ z = 150 ∨ z = 156 := by
        simp only [gaps_p53_r59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p53_r59_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p53_r59_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p53_r59_90
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p53_r59_96
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p53_r59_138
      rcases hz6_4 with rfl | hz6_5
      · exact cert_walk_p53_r59_150
      · subst hz6_5; exact cert_walk_p53_r59_156)

private theorem case_p53_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * 61^f * number ys) < 78 * powerSum 53 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum 61 f * divisorSum ys - 2 * (45 * 53^e * 61^f * number ys)) ≤ 45 * 53^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum 61 f * divisorSum ys - 2 * (45 * 53^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum 61 f * divisorSum ys - 2 * (45 * 53^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum 61 f * divisorSum ys - 2 * (45 * 53^e * 61^f * number ys) :=
  solve_H1_pair (p := 53) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p53_r61)
    (g := 194) (v_lo := 4) (r_len := 11) (minM := 145485) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 604) (n_cov := 115464) (last := 265) (L := [1, 3, 5, 9, 15, 45, 53, 61, 159, 183, 265]) (D := [305, 477, 549, 795, 915, 2385, 2745, 3233, 9699, 16165, 29097, 48495])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p53_r61_pl.down norun_p53_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p53_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 96 ∨ z = 150 ∨ z = 156 := by
        simp only [gaps_p53_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p53_r61_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p53_r61_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p53_r61_96
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p53_r61_150
      · subst hz6_3; exact cert_walk_p53_r61_156)

private theorem case_p53_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * 67^f * number ys) < 78 * powerSum 53 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum 67 f * divisorSum ys - 2 * (45 * 53^e * 67^f * number ys)) ≤ 45 * 53^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum 67 f * divisorSum ys - 2 * (45 * 53^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum 67 f * divisorSum ys - 2 * (45 * 53^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum 67 f * divisorSum ys - 2 * (45 * 53^e * 67^f * number ys) :=
  solve_H1_pair (p := 53) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p53_r67)
    (g := 248) (v_lo := 4) (r_len := 11) (minM := 159795) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 909) (n_cov := 126372) (last := 335) (L := [1, 3, 5, 9, 15, 45, 53, 67, 159, 201, 265, 335]) (D := [477, 603, 795, 1005, 2385, 3015, 3551, 10653, 17755, 31959, 53265])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p53_r67_pl.down norun_p53_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p53_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 156 := by
        simp only [gaps_p53_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p53_r67_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p53_r67_42
      · subst hz6_1; exact cert_walk_p53_r67_156)

private theorem case_p53_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * 71^f * number ys) < 78 * powerSum 53 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum 71 f * divisorSum ys - 2 * (45 * 53^e * 71^f * number ys)) ≤ 45 * 53^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum 71 f * divisorSum ys - 2 * (45 * 53^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum 71 f * divisorSum ys - 2 * (45 * 53^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum 71 f * divisorSum ys - 2 * (45 * 53^e * 71^f * number ys) :=
  solve_H1_pair (p := 53) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p53_r71)
    (g := 256) (v_lo := 4) (r_len := 11) (minM := 169335) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 937) (n_cov := 133672) (last := 355) (L := [1, 3, 5, 9, 15, 45, 53, 71, 159, 213, 265, 355]) (D := [477, 639, 795, 1065, 2385, 3195, 3763, 11289, 18815, 33867, 56445])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p53_r71_pl.down norun_p53_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p53_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 150 ∨ z = 252 := by
        simp only [gaps_p53_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p53_r71_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p53_r71_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p53_r71_150
      · subst hz6_2; exact cert_walk_p53_r71_252)

private theorem case_p53_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * 73^f * number ys) < 78 * powerSum 53 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum 73 f * divisorSum ys - 2 * (45 * 53^e * 73^f * number ys)) ≤ 45 * 53^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum 73 f * divisorSum ys - 2 * (45 * 53^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum 73 f * divisorSum ys - 2 * (45 * 53^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum 73 f * divisorSum ys - 2 * (45 * 53^e * 73^f * number ys) :=
  solve_H1_pair (p := 53) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p53_r73)
    (g := 254) (v_lo := 4) (r_len := 11) (minM := 174105) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 957) (n_cov := 137328) (last := 365) (L := [1, 3, 5, 9, 15, 45, 53, 73, 159, 219, 265, 365]) (D := [477, 657, 795, 1095, 2385, 3285, 3869, 11607, 19345, 34821, 58035])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p53_r73_pl.down norun_p53_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p53_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 84 ∨ z = 120 := by
        simp only [gaps_p53_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p53_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p53_r73_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p53_r73_84
      · subst hz6_2; exact cert_walk_p53_r73_120)

private theorem case_p53_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * 79^f * number ys) < 78 * powerSum 53 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum 79 f * divisorSum ys - 2 * (45 * 53^e * 79^f * number ys)) ≤ 45 * 53^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum 79 f * divisorSum ys - 2 * (45 * 53^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum 79 f * divisorSum ys - 2 * (45 * 53^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum 79 f * divisorSum ys - 2 * (45 * 53^e * 79^f * number ys) :=
  solve_H1_pair (p := 53) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p53_r79)
    (g := 211) (v_lo := 3) (r_len := 11) (minM := 188415) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 659) (n_cov := 148333) (last := 265) (L := [1, 3, 5, 9, 15, 45, 53, 79, 159, 237, 265]) (D := [395, 477, 711, 795, 1185, 2385, 3555, 4187, 12561, 20935, 37683, 62805])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p53_r79_pl.down norun_p53_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p53_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 ∨ z = 120 := by
        simp only [gaps_p53_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p53_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p53_r79_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p53_r79_90
      · subst hz6_2; exact cert_walk_p53_r79_120)

private theorem prime_p53 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 53 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 53^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 53^e * r^f * number ys) < 78 * powerSum 53 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 53^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 53 e * powerSum r f * divisorSum ys - 2 * (45 * 53^e * r^f * number ys)) ≤ 45 * 53^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 53 e * powerSum r f * divisorSum ys - 2 * (45 * 53^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 53 e * powerSum r f * divisorSum ys - 2 * (45 * 53^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 53^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 53 e * powerSum r f * divisorSum ys - 2 * (45 * 53^e * r^f * number ys) := by
  have hr_mem : r ∈ ([59, 61, 67, 71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 53 < x → x.Prime → x ∈ ([59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p53_r59 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p53_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p53_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p53_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_3 with rfl | hr_m_4
  · exact case_p53_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_4; exact case_p53_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p59_r61 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 59^e * 61^f * number ys < 10^21)
    (hab : 2 * (45 * 59^e * 61^f * number ys) < 78 * powerSum 59 e * powerSum 61 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 59^e * 61^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 59 e * powerSum 61 f * divisorSum ys - 2 * (45 * 59^e * 61^f * number ys)) ≤ 45 * 59^e * 61^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 59 e * powerSum 61 f * divisorSum ys - 2 * (45 * 59^e * 61^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 59 e * powerSum 61 f * divisorSum ys - 2 * (45 * 59^e * 61^f * number ys))) :
    ∃ T ⊆ (45 * 59^e * 61^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 59 e * powerSum 61 f * divisorSum ys - 2 * (45 * 59^e * 61^f * number ys) :=
  solve_H1_pair (p := 59) (r := 61) (e := e) (f := f) (ys := ys) (gaps := gaps_p59_r61)
    (g := 519) (v_lo := 9) (r_len := 11) (minM := 161955) (mult := 32) (capB := 179000000000)
    (mr := 3) (k := 1169) (n_cov := 127685) (last := 531) (L := [1, 3, 5, 9, 15, 45, 59, 61, 177, 183, 295, 305, 531]) (D := [549, 885, 915, 2655, 2745, 3599, 10797, 17995, 32391, 53985])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p59_r61_pl.down norun_p59_r61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p59_r61 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 96 ∨ z = 102 ∨ z = 156 ∨ z = 162 ∨ z = 456 ∨ z = 462 := by
        simp only [gaps_p59_r61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p59_r61_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p59_r61_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p59_r61_96
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p59_r61_102
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p59_r61_156
      rcases hz6_4 with rfl | hz6_5
      · exact cert_walk_p59_r61_162
      rcases hz6_5 with rfl | hz6_6
      · exact cert_walk_p59_r61_456
      · subst hz6_6; exact cert_walk_p59_r61_462)

private theorem case_p59_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 59^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 59^e * 67^f * number ys) < 78 * powerSum 59 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 59^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 59 e * powerSum 67 f * divisorSum ys - 2 * (45 * 59^e * 67^f * number ys)) ≤ 45 * 59^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 59 e * powerSum 67 f * divisorSum ys - 2 * (45 * 59^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 59 e * powerSum 67 f * divisorSum ys - 2 * (45 * 59^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 59^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 59 e * powerSum 67 f * divisorSum ys - 2 * (45 * 59^e * 67^f * number ys) :=
  solve_H1_pair (p := 59) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p59_r67)
    (g := 212) (v_lo := 4) (r_len := 11) (minM := 177885) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 664) (n_cov := 140142) (last := 295) (L := [1, 3, 5, 9, 15, 45, 59, 67, 177, 201, 295]) (D := [335, 531, 603, 885, 1005, 2655, 3015, 3953, 11859, 19765, 35577, 59295])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p59_r67_pl.down norun_p59_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p59_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 102 ∨ z = 162 ∨ z = 168 := by
        simp only [gaps_p59_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p59_r67_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p59_r67_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p59_r67_102
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p59_r67_162
      · subst hz6_3; exact cert_walk_p59_r67_168)

private theorem case_p59_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 59^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 59^e * 71^f * number ys) < 78 * powerSum 59 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 59^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 59 e * powerSum 71 f * divisorSum ys - 2 * (45 * 59^e * 71^f * number ys)) ≤ 45 * 59^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 59 e * powerSum 71 f * divisorSum ys - 2 * (45 * 59^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 59 e * powerSum 71 f * divisorSum ys - 2 * (45 * 59^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 59^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 59 e * powerSum 71 f * divisorSum ys - 2 * (45 * 59^e * 71^f * number ys) :=
  solve_H1_pair (p := 59) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p59_r71)
    (g := 224) (v_lo := 4) (r_len := 11) (minM := 188505) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 668) (n_cov := 148230) (last := 295) (L := [1, 3, 5, 9, 15, 45, 59, 71, 177, 213, 295]) (D := [355, 531, 639, 885, 1065, 2655, 3195, 4189, 12567, 20945, 37701, 62835])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p59_r71_pl.down norun_p59_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p59_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 102 ∨ z = 156 ∨ z = 168 ∨ z = 174 := by
        simp only [gaps_p59_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p59_r71_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p59_r71_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p59_r71_102
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p59_r71_156
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p59_r71_168
      · subst hz6_4; exact cert_walk_p59_r71_174)

private theorem case_p59_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 59^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 59^e * 73^f * number ys) < 78 * powerSum 59 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 59^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 59 e * powerSum 73 f * divisorSum ys - 2 * (45 * 59^e * 73^f * number ys)) ≤ 45 * 59^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 59 e * powerSum 73 f * divisorSum ys - 2 * (45 * 59^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 59 e * powerSum 73 f * divisorSum ys - 2 * (45 * 59^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 59^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 59 e * powerSum 73 f * divisorSum ys - 2 * (45 * 59^e * 73^f * number ys) :=
  solve_H1_pair (p := 59) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p59_r73)
    (g := 221) (v_lo := 3) (r_len := 11) (minM := 193815) (mult := 23) (capB := 152000000000)
    (mr := 3) (k := 1044) (n_cov := 152283) (last := 365) (L := [1, 3, 5, 9, 15, 45, 59, 73, 177, 219, 295, 365]) (D := [531, 657, 885, 1095, 2655, 3285, 4307, 12921, 21535, 38763, 64605])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p59_r73_pl.down norun_p59_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p59_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 168 ∨ z = 174 ∨ z = 216 := by
        simp only [gaps_p59_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p59_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p59_r73_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p59_r73_168
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p59_r73_174
      · subst hz6_3; exact cert_walk_p59_r73_216)

private theorem case_p59_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 59^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 59^e * 79^f * number ys) < 78 * powerSum 59 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 59^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 59 e * powerSum 79 f * divisorSum ys - 2 * (45 * 59^e * 79^f * number ys)) ≤ 45 * 59^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 59 e * powerSum 79 f * divisorSum ys - 2 * (45 * 59^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 59 e * powerSum 79 f * divisorSum ys - 2 * (45 * 59^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 59^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 59 e * powerSum 79 f * divisorSum ys - 2 * (45 * 59^e * 79^f * number ys) :=
  solve_H1_pair (p := 59) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p59_r79)
    (g := 278) (v_lo := 4) (r_len := 11) (minM := 209745) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 1041) (n_cov := 164376) (last := 395) (L := [1, 3, 5, 9, 15, 45, 59, 79, 177, 237, 295, 395]) (D := [531, 711, 885, 1185, 2655, 3555, 4661, 13983, 23305, 41949, 69915])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p59_r79_pl.down norun_p59_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p59_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 90 ∨ z = 126 ∨ z = 174 := by
        simp only [gaps_p59_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p59_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p59_r79_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p59_r79_90
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p59_r79_126
      · subst hz6_3; exact cert_walk_p59_r79_174)

private theorem prime_p59 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 59 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 59^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 59^e * r^f * number ys) < 78 * powerSum 59 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 59^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 59 e * powerSum r f * divisorSum ys - 2 * (45 * 59^e * r^f * number ys)) ≤ 45 * 59^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 59 e * powerSum r f * divisorSum ys - 2 * (45 * 59^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 59 e * powerSum r f * divisorSum ys - 2 * (45 * 59^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 59^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 59 e * powerSum r f * divisorSum ys - 2 * (45 * 59^e * r^f * number ys) := by
  have hr_mem : r ∈ ([61, 67, 71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 59 < x → x.Prime → x ∈ ([61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p59_r61 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p59_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p59_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_2 with rfl | hr_m_3
  · exact case_p59_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_3; exact case_p59_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p61_r67 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 61^e * 67^f * number ys < 10^21)
    (hab : 2 * (45 * 61^e * 67^f * number ys) < 78 * powerSum 61 e * powerSum 67 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 61^e * 67^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 61 e * powerSum 67 f * divisorSum ys - 2 * (45 * 61^e * 67^f * number ys)) ≤ 45 * 61^e * 67^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 61 e * powerSum 67 f * divisorSum ys - 2 * (45 * 61^e * 67^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 61 e * powerSum 67 f * divisorSum ys - 2 * (45 * 61^e * 67^f * number ys))) :
    ∃ T ⊆ (45 * 61^e * 67^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 61 e * powerSum 67 f * divisorSum ys - 2 * (45 * 61^e * 67^f * number ys) :=
  solve_H1_pair (p := 61) (r := 67) (e := e) (f := f) (ys := ys) (gaps := gaps_p61_r67)
    (g := 485) (v_lo := 8) (r_len := 11) (minM := 183915) (mult := 30) (capB := 174000000000)
    (mr := 3) (k := 1293) (n_cov := 144447) (last := 549) (L := [1, 3, 5, 9, 15, 45, 61, 67, 183, 201, 305, 335, 549]) (D := [603, 915, 1005, 2745, 3015, 4087, 12261, 20435, 36783, 61305])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p61_r67_pl.down norun_p61_r67_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p61_r67 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 102 ∨ z = 108 ∨ z = 150 ∨ z = 162 ∨ z = 168 ∨ z = 180 := by
        simp only [gaps_p61_r67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p61_r67_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p61_r67_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p61_r67_102
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p61_r67_108
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p61_r67_150
      rcases hz6_4 with rfl | hz6_5
      · exact cert_walk_p61_r67_162
      rcases hz6_5 with rfl | hz6_6
      · exact cert_walk_p61_r67_168
      · subst hz6_6; exact cert_walk_p61_r67_180)

private theorem case_p61_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 61^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 61^e * 71^f * number ys) < 78 * powerSum 61 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 61^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 61 e * powerSum 71 f * divisorSum ys - 2 * (45 * 61^e * 71^f * number ys)) ≤ 45 * 61^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 61 e * powerSum 71 f * divisorSum ys - 2 * (45 * 61^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 61 e * powerSum 71 f * divisorSum ys - 2 * (45 * 61^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 61^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 61 e * powerSum 71 f * divisorSum ys - 2 * (45 * 61^e * 71^f * number ys) :=
  solve_H1_pair (p := 61) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p61_r71)
    (g := 239) (v_lo := 4) (r_len := 11) (minM := 194895) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 671) (n_cov := 153057) (last := 305) (L := [1, 3, 5, 9, 15, 45, 61, 71, 183, 213, 305]) (D := [355, 549, 639, 915, 1065, 2745, 3195, 4331, 12993, 21655, 38979, 64965])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p61_r71_pl.down norun_p61_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p61_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 102 ∨ z = 108 ∨ z = 168 ∨ z = 174 := by
        simp only [gaps_p61_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p61_r71_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p61_r71_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p61_r71_102
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p61_r71_108
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p61_r71_168
      · subst hz6_4; exact cert_walk_p61_r71_174)

private theorem case_p61_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 61^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 61^e * 73^f * number ys) < 78 * powerSum 61 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 61^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 61 e * powerSum 73 f * divisorSum ys - 2 * (45 * 61^e * 73^f * number ys)) ≤ 45 * 61^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 61 e * powerSum 73 f * divisorSum ys - 2 * (45 * 61^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 61 e * powerSum 73 f * divisorSum ys - 2 * (45 * 61^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 61^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 61 e * powerSum 73 f * divisorSum ys - 2 * (45 * 61^e * 73^f * number ys) :=
  solve_H1_pair (p := 61) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p61_r73)
    (g := 409) (v_lo := 6) (r_len := 11) (minM := 200385) (mult := 27) (capB := 165000000000)
    (mr := 3) (k := 1423) (n_cov := 157069) (last := 549) (L := [1, 3, 5, 9, 15, 45, 61, 73, 183, 219, 305, 365, 549]) (D := [657, 915, 1095, 2745, 3285, 4453, 13359, 22265, 40077, 66795])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p61_r73_pl.down norun_p61_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p61_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 108 ∨ z = 156 ∨ z = 168 ∨ z = 174 := by
        simp only [gaps_p61_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p61_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p61_r73_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p61_r73_108
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p61_r73_156
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p61_r73_168
      · subst hz6_4; exact cert_walk_p61_r73_174)

private theorem case_p61_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 61^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 61^e * 79^f * number ys) < 78 * powerSum 61 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 61^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 61 e * powerSum 79 f * divisorSum ys - 2 * (45 * 61^e * 79^f * number ys)) ≤ 45 * 61^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 61 e * powerSum 79 f * divisorSum ys - 2 * (45 * 61^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 61 e * powerSum 79 f * divisorSum ys - 2 * (45 * 61^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 61^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 61 e * powerSum 79 f * divisorSum ys - 2 * (45 * 61^e * 79^f * number ys) :=
  solve_H1_pair (p := 61) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p61_r79)
    (g := 284) (v_lo := 4) (r_len := 11) (minM := 216855) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 1053) (n_cov := 169740) (last := 395) (L := [1, 3, 5, 9, 15, 45, 61, 79, 183, 237, 305, 395]) (D := [549, 711, 915, 1185, 2745, 3555, 4819, 14457, 24095, 43371, 72285])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p61_r79_pl.down norun_p61_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p61_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 162 ∨ z = 174 ∨ z = 180 ∨ z = 222 := by
        simp only [gaps_p61_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p61_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p61_r79_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p61_r79_162
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p61_r79_174
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p61_r79_180
      · subst hz6_4; exact cert_walk_p61_r79_222)

private theorem prime_p61 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 61 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 61^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 61^e * r^f * number ys) < 78 * powerSum 61 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 61^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 61 e * powerSum r f * divisorSum ys - 2 * (45 * 61^e * r^f * number ys)) ≤ 45 * 61^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 61 e * powerSum r f * divisorSum ys - 2 * (45 * 61^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 61 e * powerSum r f * divisorSum ys - 2 * (45 * 61^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 61^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 61 e * powerSum r f * divisorSum ys - 2 * (45 * 61^e * r^f * number ys) := by
  have hr_mem : r ∈ ([67, 71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 61 < x → x.Prime → x ∈ ([67, 71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p61_r67 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p61_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_1 with rfl | hr_m_2
  · exact case_p61_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_2; exact case_p61_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

private theorem case_p67_r71 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 67^e * 71^f * number ys < 10^21)
    (hab : 2 * (45 * 67^e * 71^f * number ys) < 78 * powerSum 67 e * powerSum 71 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 67^e * 71^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 67 e * powerSum 71 f * divisorSum ys - 2 * (45 * 67^e * 71^f * number ys)) ≤ 45 * 67^e * 71^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 67 e * powerSum 71 f * divisorSum ys - 2 * (45 * 67^e * 71^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 67 e * powerSum 71 f * divisorSum ys - 2 * (45 * 67^e * 71^f * number ys))) :
    ∃ T ⊆ (45 * 67^e * 71^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 67 e * powerSum 71 f * divisorSum ys - 2 * (45 * 67^e * 71^f * number ys) :=
  solve_H1_pair (p := 67) (r := 71) (e := e) (f := f) (ys := ys) (gaps := gaps_p67_r71)
    (g := 391) (v_lo := 6) (r_len := 11) (minM := 214065) (mult := 27) (capB := 165000000000)
    (mr := 3) (k := 1531) (n_cov := 167431) (last := 603) (L := [1, 3, 5, 9, 15, 45, 67, 71, 201, 213, 335, 355, 603]) (D := [639, 1005, 1065, 3015, 3195, 4757, 14271, 23785, 42813, 71355])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p67_r71_pl.down norun_p67_r71_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p67_r71 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 102 ∨ z = 108 ∨ z = 114 ∨ z = 174 ∨ z = 180 ∨ z = 306 ∨ z = 324 := by
        simp only [gaps_p67_r71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p67_r71_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p67_r71_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p67_r71_102
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p67_r71_108
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p67_r71_114
      rcases hz6_4 with rfl | hz6_5
      · exact cert_walk_p67_r71_174
      rcases hz6_5 with rfl | hz6_6
      · exact cert_walk_p67_r71_180
      rcases hz6_6 with rfl | hz6_7
      · exact cert_walk_p67_r71_306
      · subst hz6_7; exact cert_walk_p67_r71_324)

private theorem case_p67_r73 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 67^e * 73^f * number ys < 10^21)
    (hab : 2 * (45 * 67^e * 73^f * number ys) < 78 * powerSum 67 e * powerSum 73 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 67^e * 73^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 67 e * powerSum 73 f * divisorSum ys - 2 * (45 * 67^e * 73^f * number ys)) ≤ 45 * 67^e * 73^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 67 e * powerSum 73 f * divisorSum ys - 2 * (45 * 67^e * 73^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 67 e * powerSum 73 f * divisorSum ys - 2 * (45 * 67^e * 73^f * number ys))) :
    ∃ T ⊆ (45 * 67^e * 73^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 67 e * powerSum 73 f * divisorSum ys - 2 * (45 * 67^e * 73^f * number ys) :=
  solve_H1_pair (p := 67) (r := 73) (e := e) (f := f) (ys := ys) (gaps := gaps_p67_r73)
    (g := 531) (v_lo := 8) (r_len := 11) (minM := 220095) (mult := 30) (capB := 174000000000)
    (mr := 3) (k := 1409) (n_cov := 171869) (last := 603) (L := [1, 3, 5, 9, 15, 45, 67, 73, 201, 219, 335, 365, 603]) (D := [657, 1005, 1095, 3015, 3285, 4891, 14673, 24455, 44019, 73365])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p67_r73_pl.down norun_p67_r73_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p67_r73 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 108 ∨ z = 114 ∨ z = 162 ∨ z = 174 ∨ z = 180 ∨ z = 192 := by
        simp only [gaps_p67_r73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p67_r73_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p67_r73_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p67_r73_108
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p67_r73_114
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p67_r73_162
      rcases hz6_4 with rfl | hz6_5
      · exact cert_walk_p67_r73_174
      rcases hz6_5 with rfl | hz6_6
      · exact cert_walk_p67_r73_180
      · subst hz6_6; exact cert_walk_p67_r73_192)

private theorem case_p67_r79 (e f : ℕ) (ys : Coordinates)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 67^e * 79^f * number ys < 10^21)
    (hab : 2 * (45 * 67^e * 79^f * number ys) < 78 * powerSum 67 e * powerSum 79 f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 67^e * 79^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 67 e * powerSum 79 f * divisorSum ys - 2 * (45 * 67^e * 79^f * number ys)) ≤ 45 * 67^e * 79^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 67 e * powerSum 79 f * divisorSum ys - 2 * (45 * 67^e * 79^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 67 e * powerSum 79 f * divisorSum ys - 2 * (45 * 67^e * 79^f * number ys))) :
    ∃ T ⊆ (45 * 67^e * 79^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 67 e * powerSum 79 f * divisorSum ys - 2 * (45 * 67^e * 79^f * number ys) :=
  solve_H1_pair (p := 67) (r := 79) (e := e) (f := f) (ys := ys) (gaps := gaps_p67_r79)
    (g := 248) (v_lo := 4) (r_len := 11) (minM := 238185) (mult := 24) (capB := 155000000000)
    (mr := 3) (k := 748) (n_cov := 185886) (last := 335) (L := [1, 3, 5, 9, 15, 45, 67, 79, 201, 237, 335]) (D := [395, 603, 711, 1005, 1185, 3015, 3555, 5293, 15879, 26465, 47637, 79395])
    (by decide) (by decide) (by decide) (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E rfl (by norm_num) (by norm_num) (by norm_num)
    seed_p67_r79_pl.down norun_p67_r79_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p67_r79 (fun z hz h2 h3 => by
      have hz6 : z = 36 ∨ z = 42 ∨ z = 114 ∨ z = 168 ∨ z = 180 ∨ z = 186 ∨ z = 198 := by
        simp only [gaps_p67_r79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz6 with rfl | hz6_0
      · exact cert_walk_p67_r79_36
      rcases hz6_0 with rfl | hz6_1
      · exact cert_walk_p67_r79_42
      rcases hz6_1 with rfl | hz6_2
      · exact cert_walk_p67_r79_114
      rcases hz6_2 with rfl | hz6_3
      · exact cert_walk_p67_r79_168
      rcases hz6_3 with rfl | hz6_4
      · exact cert_walk_p67_r79_180
      rcases hz6_4 with rfl | hz6_5
      · exact cert_walk_p67_r79_186
      · subst hz6_5; exact cert_walk_p67_r79_198)

private theorem prime_p67 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (hpr : 67 < r) (hr_lt : r < 81)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 45 * 67^e * r^f * number ys < 10^21)
    (hab : 2 * (45 * 67^e * r^f * number ys) < 78 * powerSum 67 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (45 * 67^e * r^f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (78 * powerSum 67 e * powerSum r f * divisorSum ys - 2 * (45 * 67^e * r^f * number ys)) ≤ 45 * 67^e * r^f * number ys)
    (h2E : 2 ∣ (78 * powerSum 67 e * powerSum r f * divisorSum ys - 2 * (45 * 67^e * r^f * number ys)))
    (h3E : 3 ∣ (78 * powerSum 67 e * powerSum r f * divisorSum ys - 2 * (45 * 67^e * r^f * number ys))) :
    ∃ T ⊆ (45 * 67^e * r^f * number ys).properDivisors,
      ∑ d ∈ T, d = 78 * powerSum 67 e * powerSum r f * divisorSum ys - 2 * (45 * 67^e * r^f * number ys) := by
  have hr_mem : r ∈ ([71, 73, 79] : List ℕ) := by
    have hchk : ∀ x < 81, 67 < x → x.Prime → x ∈ ([71, 73, 79] : List ℕ) := by decide +kernel
    exact hchk r hr_lt hpr hr_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | hr_m_0
  · exact case_p67_r71 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  rcases hr_m_0 with rfl | hr_m_1
  · exact case_p67_r73 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E
  · subst hr_m_1; exact case_p67_r79 e f ys he hf fit rep hne hmin lu hnlt hab hprim h4E h2E h3E

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hb5 : b.factorization 5 = 1) (hn17b : ¬ 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b)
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
  have hp_ge29 : 29 ≤ p := by
    have hpmem : (p, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpdvd : p ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
    have hp_lt_q : p < q := by
      have hqmem' : (q, n.factorization q) ∈ (p, e) :: (r, f) :: ys := by
        rcases List.mem_cons.mp qmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · exact h
      rcases List.mem_cons.mp hqmem' with h | h
      · have hpeq : p = q := (congrArg Prod.fst h).symm
        have hy_gt : p < r := hpr
        have hy_le : r ≤ q := xmax (r, f) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        omega
      · exact (List.pairwise_cons.mp sorted1).1 _ h
    have hpb : p ∣ b := by
      rcases hp_pr.dvd_mul.mp hpdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hp_pr hq).mp h; omega
    have : p ≠ 17 := fun h => hn17b (h ▸ hpb)
    have : p ≠ 19 := fun h => hn19b (h ▸ hpb)
    have : p ≠ 23 := fun h => hn23b (h ▸ hpb)
    have hchk : ∀ x < 29, 17 ≤ x → x.Prime → x = 17 ∨ x = 19 ∨ x = 23 := by decide +kernel
    by_contra! hlt
    rcases hchk p hlt hp_ge17 hp_pr with h | h | h <;> omega
  have hp_mem : p ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by
    have hchk : ∀ x < 71, 29 ≤ x → x.Prime → x ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by decide +kernel
    exact hchk p hp_lt71 hp_ge29 hp_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  rcases hp_mem with rfl | hp_m_0
  · exact prime_p29 e r f ys hr_pr hpr (h_r_bound (p0 := 29) (K := 8) (cp := 90) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_0 with rfl | hp_m_1
  · exact prime_p31 e r f ys hr_pr hpr (h_r_bound (p0 := 31) (K := 8) (cp := 90) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_1 with rfl | hp_m_2
  · exact prime_p37 e r f ys hr_pr hpr (h_r_bound (p0 := 37) (K := 8) (cp := 90) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_2 with rfl | hp_m_3
  · exact prime_p41 e r f ys hr_pr hpr (h_r_bound (p0 := 41) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_3 with rfl | hp_m_4
  · exact prime_p43 e r f ys hr_pr hpr (h_r_bound (p0 := 43) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_4 with rfl | hp_m_5
  · exact prime_p47 e r f ys hr_pr hpr (h_r_bound (p0 := 47) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_5 with rfl | hp_m_6
  · exact prime_p53 e r f ys hr_pr hpr (h_r_bound (p0 := 53) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_6 with rfl | hp_m_7
  · exact prime_p59 e r f ys hr_pr hpr (h_r_bound (p0 := 59) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  rcases hp_m_7 with rfl | hp_m_8
  · exact prime_p61 e r f ys hr_pr hpr (h_r_bound (p0 := 61) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr
  · subst hp_m_8; exact prime_p67 e r f ys hr_pr hpr (h_r_bound (p0 := 67) (K := 7) (cp := 81) (by decide) (by decide) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne (by simpa using hmin_ys) hlu_ys hnlt_pr hab_pr hprim_pr h4E_pr h2E_pr h3E_pr

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hn17b hn19b hn23b hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hn17b hn19b hn23b hb hq largest bound odd abundant primitive three_n hgt4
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
