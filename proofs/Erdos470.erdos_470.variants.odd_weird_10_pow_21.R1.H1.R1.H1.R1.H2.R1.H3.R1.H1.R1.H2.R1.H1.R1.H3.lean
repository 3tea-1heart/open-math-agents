import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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

def caseMinM (_C : Case) : ℕ := 3213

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
  lower : 7 ≤ C.p ∧ 17 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 23
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 17 ≤ C.q) ∧ g ≤ 23 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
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

def case7_17 : Case := ⟨7,17,[2, 5, 6, 14, 15, 23]⟩
def casesList := [case7_17]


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

theorem chooseCase {p' q' : ℕ} (hcond : p' = 7) (hq_eq : q' = 17) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case7_17, List.mem_cons_self, hcond, hq_eq⟩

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
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=3) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*11^8 := by
    have v : 27 ≤ 3^3 := by decide
    have h : 3213 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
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
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 7) (hq_eq : q = 17) (rep : LastSingle ((t,e)::xs))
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
  have r := apply_case hm hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (hn5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (h17b : 17 ∣ b)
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
  have hv_ne13 : v ≠ 13 := fun h => hn13b (h ▸ hvb)
  have hv_eq : v = 17 := by
    have hvn : 17 ∣ n := dvd_mul_of_dvd_left h17b _
    have hvmem : (17, n.factorization 17) ∈ (v, l) :: (t, e) :: ys := by
      have h : (17, n.factorization 17) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 17 = p at this; linarith
        · exact h
    rcases List.mem_cons.mp hvmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 17 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have hvodd : Odd v := tail.2.2.2.2.2.2.2.2.1
      obtain ⟨k, hk⟩ := hvodd
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
      clear h7b h17b; omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_17_pl : PLift (Seeded case7_17) := ⟨
  start (g:=23) (k:=112) (n:=993) (last:=51)
    (L:=[1, 3, 7, 9, 17, 21, 27, 51]) (D:=[63, 119, 153, 189, 357]) (by decide +kernel)⟩
theorem seed7_17 : Seeded case7_17 := seed7_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_10_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_10 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 1 21 = true := boot7_17_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1404081 2764800) 42 25 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_15 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1404081 2764800) 42 25 = true := boot7_17_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1404081 2764800) 108 109 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_16 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1404081 2764800) 108 109 = true := boot7_17_bo_16_pl.down

theorem boot7_17_bc_17 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1404081 2764800) 150 25 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_15 boot7_17_bo_16

theorem boot7_17_bt_14 : bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (23+2) 1404081 2764800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_17

theorem boot7_17_bh1_13 : (Nat.ble 220000000000 1404081 || bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (23+2) 1404081 2764800) = true := or_right_true boot7_17_bt_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_18_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (23+2)) 29 1404081 2764800 115200 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_18 : powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (23+2)) 29 1404081 2764800 115200 = true := boot7_17_bh2_18_pl.down

theorem boot7_17_bp23_12 : powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (23+2)) 30 61047 115200 115200 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_13 boot7_17_bh2_18

theorem boot7_17_bo_11 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 1 23 = true := testOdd_one (or_right_true boot7_17_bp23_12)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_19_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_19 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 2 25 = true := boot7_17_bo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_24_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1770363 3456000) 41 31 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_24 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1770363 3456000) 41 31 = true := boot7_17_bo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_25_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1770363 3456000) 70 113 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_25 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1770363 3456000) 70 113 = true := boot7_17_bo_25_pl.down

theorem boot7_17_bc_26 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 5 1770363 3456000) 111 31 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_24 boot7_17_bo_25

theorem boot7_17_bt_23 : bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (29+2) 1770363 3456000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_26

theorem boot7_17_bh1_22 : (Nat.ble 220000000000 1770363 || bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (29+2) 1770363 3456000) = true := or_right_true boot7_17_bt_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_27_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (29+2)) 29 1770363 3456000 115200 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_27 : powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (29+2)) 29 1770363 3456000 115200 = true := boot7_17_bh2_27_pl.down

theorem boot7_17_bp29_21 : powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 6 (29+2)) 30 61047 115200 115200 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_22 boot7_17_bh2_27

theorem boot7_17_bo_20 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 1 29 = true := testOdd_one (or_right_true boot7_17_bp29_21)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_28_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_28 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 3 31 = true := boot7_17_bo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_29_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 3 37 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_29 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 3 37 = true := boot7_17_bo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_30_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 5 43 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_30 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 5 43 = true := boot7_17_bo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_31_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 25 53 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_31 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 25 53 = true := boot7_17_bo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_32_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 12 103 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_32 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 12 103 = true := boot7_17_bo_32_pl.down

theorem boot7_17_bc_33 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 2 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_10 boot7_17_bo_11

theorem boot7_17_bc_34 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 4 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_33 boot7_17_bo_19

theorem boot7_17_bc_35 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 5 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_34 boot7_17_bo_20

theorem boot7_17_bc_36 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 8 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_35 boot7_17_bo_28

theorem boot7_17_bc_37 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 11 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_36 boot7_17_bo_29

theorem boot7_17_bc_38 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 16 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_37 boot7_17_bo_30

theorem boot7_17_bc_39 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 41 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_38 boot7_17_bo_31

theorem boot7_17_bc_40 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 61047 115200) 53 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_39 boot7_17_bo_32

theorem boot7_17_bt_9 : bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2) 61047 115200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_40

theorem boot7_17_bh1_8 : (Nat.ble 220000000000 61047 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2) 61047 115200) = true := or_right_true boot7_17_bt_9

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_41_pl : PLift (powLoop 19 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2)) 29 61047 115200 5760 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_41 : powLoop 19 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2)) 29 61047 115200 5760 = true := boot7_17_bh2_41_pl.down

theorem boot7_17_bp19_7 : powLoop 19 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2)) 30 3213 5760 5760 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_8 boot7_17_bh2_41

theorem boot7_17_bo_6 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 19 = true := testOdd_one (or_right_true boot7_17_bp19_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_42_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_42 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 21 = true := boot7_17_bo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_47_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_47 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 3 25 = true := boot7_17_bo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_48_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 5 31 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_48 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 5 31 = true := boot7_17_bo_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_49_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 13 41 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_49 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 13 41 = true := boot7_17_bo_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_50_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 23 67 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_50 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 23 67 = true := boot7_17_bo_50_pl.down

theorem boot7_17_bc_51 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 8 25 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_47 boot7_17_bo_48

theorem boot7_17_bc_52 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 21 25 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_51 boot7_17_bo_49

theorem boot7_17_bc_53 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 73899 138240) 44 25 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_52 boot7_17_bo_50

theorem boot7_17_bt_46 : bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2) 73899 138240 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_53

theorem boot7_17_bh1_45 : (Nat.ble 220000000000 73899 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2) 73899 138240) = true := or_right_true boot7_17_bt_46

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_54_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2)) 29 73899 138240 5760 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_54 : powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2)) 29 73899 138240 5760 = true := boot7_17_bh2_54_pl.down

theorem boot7_17_bp23_44 : powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2)) 30 3213 5760 5760 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_45 boot7_17_bh2_54

theorem boot7_17_bo_43 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 23 = true := testOdd_one (or_right_true boot7_17_bp23_44)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_55_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_55 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 2 25 = true := boot7_17_bo_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_60_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 93177 172800) 11 31 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_60 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 93177 172800) 11 31 = true := boot7_17_bo_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_61_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 93177 172800) 30 53 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_61 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 93177 172800) 30 53 = true := boot7_17_bo_61_pl.down

theorem boot7_17_bc_62 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 93177 172800) 41 31 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_60 boot7_17_bo_61

theorem boot7_17_bt_59 : bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2) 93177 172800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_62

theorem boot7_17_bh1_58 : (Nat.ble 220000000000 93177 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2) 93177 172800) = true := or_right_true boot7_17_bt_59

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_63_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2)) 29 93177 172800 5760 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_63 : powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2)) 29 93177 172800 5760 = true := boot7_17_bh2_63_pl.down

theorem boot7_17_bp29_57 : powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2)) 30 3213 5760 5760 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_58 boot7_17_bh2_63

theorem boot7_17_bo_56 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 29 = true := testOdd_one (or_right_true boot7_17_bp29_57)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_68_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 99603 184320) 22 33 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_68 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 99603 184320) 22 33 = true := boot7_17_bo_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_69_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 99603 184320) 18 77 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_69 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 99603 184320) 18 77 = true := boot7_17_bo_69_pl.down

theorem boot7_17_bc_70 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 99603 184320) 40 33 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_68 boot7_17_bo_69

theorem boot7_17_bt_67 : bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (31+2) 99603 184320 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_70

theorem boot7_17_bh1_66 : (Nat.ble 220000000000 99603 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (31+2) 99603 184320) = true := or_right_true boot7_17_bt_67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_71_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (31+2)) 29 99603 184320 5760 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_71 : powLoop 31 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (31+2)) 29 99603 184320 5760 = true := boot7_17_bh2_71_pl.down

theorem boot7_17_bp31_65 : powLoop 31 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (31+2)) 30 3213 5760 5760 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_66 boot7_17_bh2_71

theorem boot7_17_bo_64 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 31 = true := testOdd_one (or_right_true boot7_17_bp31_65)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_72_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 4 33 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_72 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 4 33 = true := boot7_17_bo_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_73_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 41 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_73 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 1 41 = true := boot7_17_bo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_74_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 3 43 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_74 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 3 43 = true := boot7_17_bo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_75_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 21 49 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_75 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 21 49 = true := boot7_17_bo_75_pl.down

theorem boot7_17_bc_76 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 2 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_6 boot7_17_bo_42

theorem boot7_17_bc_77 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 3 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_76 boot7_17_bo_43

theorem boot7_17_bc_78 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 5 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_77 boot7_17_bo_55

theorem boot7_17_bc_79 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 6 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_78 boot7_17_bo_56

theorem boot7_17_bc_80 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 7 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_79 boot7_17_bo_64

theorem boot7_17_bc_81 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 11 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_80 boot7_17_bo_72

theorem boot7_17_bc_82 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 12 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_81 boot7_17_bo_73

theorem boot7_17_bc_83 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 15 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_82 boot7_17_bo_74

theorem boot7_17_bc_84 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 3213 5760) 36 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_83 boot7_17_bo_75

theorem boot7_17_b8_5 : bootstrap (caseMinM case7_17) (caseMult case7_17) 8 (case7_17.q+2) 3213 5760 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_84

theorem boot7_17_BL1h1_4 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (bootBody case7_17) 3213 5760) = true := or_right_true boot7_17_b8_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_88_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 2 19 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_88 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 2 19 = true := boot7_17_bo_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_89_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 4 23 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_89 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 4 23 = true := boot7_17_bo_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_90_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 25 31 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_90 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 25 31 = true := boot7_17_bo_90_pl.down

theorem boot7_17_bc_91 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 6 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_88 boot7_17_bo_89

theorem boot7_17_bc_92 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 54621 98240) 31 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_91 boot7_17_bo_90

theorem boot7_17_b8_87 : bootstrap (caseMinM case7_17) (caseMult case7_17) 8 (case7_17.q+2) 54621 98240 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_92

theorem boot7_17_BL1h1_86 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 54621 || (bootBody case7_17) 54621 98240) = true := or_right_true boot7_17_b8_87

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_BL1h2_93_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 28 54621 98240 320 = true) := ⟨by decide +kernel⟩
theorem boot7_17_BL1h2_93 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 28 54621 98240 320 = true := boot7_17_BL1h2_93_pl.down

theorem boot7_17_BL1h2_85 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 29 3213 5760 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL1h1_86 boot7_17_BL1h2_93

theorem boot7_17_BL1_3 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL1h1_4 boot7_17_BL1h2_85

theorem boot7_17_BL0h1_2 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 189 || (bootQ case7_17) 189 320) = true := or_right_true boot7_17_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_103_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 427329 820800) 19 21 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_103 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 427329 820800) 19 21 = true := boot7_17_bo_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_104_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 427329 820800) 62 59 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_104 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 427329 820800) 62 59 = true := boot7_17_bo_104_pl.down

theorem boot7_17_bc_105 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 427329 820800) 81 21 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_103 boot7_17_bo_104

theorem boot7_17_bt_102 : bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2) 427329 820800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_105

theorem boot7_17_bh1_101 : (Nat.ble 220000000000 427329 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2) 427329 820800) = true := or_right_true boot7_17_bt_102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_106_pl : PLift (powLoop 19 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2)) 29 427329 820800 41040 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_106 : powLoop 19 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2)) 29 427329 820800 41040 = true := boot7_17_bh2_106_pl.down

theorem boot7_17_bp19_100 : powLoop 19 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (19+2)) 30 22491 41040 41040 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_101 boot7_17_bh2_106

theorem boot7_17_bo_99 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 1 19 = true := testOdd_one (or_right_true boot7_17_bp19_100)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_107_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_107 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 1 21 = true := boot7_17_bo_107_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_112_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 517293 984960) 12 25 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_112 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 517293 984960) 12 25 = true := boot7_17_bo_112_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_113_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 517293 984960) 49 49 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_113 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 517293 984960) 49 49 = true := boot7_17_bo_113_pl.down

theorem boot7_17_bc_114 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 6 517293 984960) 61 25 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_112 boot7_17_bo_113

theorem boot7_17_bt_111 : bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2) 517293 984960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_114

theorem boot7_17_bh1_110 : (Nat.ble 220000000000 517293 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2) 517293 984960) = true := or_right_true boot7_17_bt_111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_115_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2)) 29 517293 984960 41040 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_115 : powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2)) 29 517293 984960 41040 = true := boot7_17_bh2_115_pl.down

theorem boot7_17_bp23_109 : powLoop 23 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (23+2)) 30 22491 41040 41040 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_110 boot7_17_bh2_115

theorem boot7_17_bo_108 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 1 23 = true := testOdd_one (or_right_true boot7_17_bp23_109)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_116_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_116 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 2 25 = true := boot7_17_bo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh1_119_pl : PLift ((Nat.ble 220000000000 652239 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2) 652239 1231200) = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh1_119 : (Nat.ble 220000000000 652239 || bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2) 652239 1231200) = true := boot7_17_bh1_119_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bh2_120_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2)) 29 652239 1231200 41040 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bh2_120 : powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2)) 29 652239 1231200 41040 = true := boot7_17_bh2_120_pl.down

theorem boot7_17_bp29_118 : powLoop 29 220000000000 (bootstrap (caseMinM case7_17) (caseMult case7_17) 7 (29+2)) 30 22491 41040 41040 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_bh1_119 boot7_17_bh2_120

theorem boot7_17_bo_117 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 1 29 = true := testOdd_one (or_right_true boot7_17_bp29_118)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_121_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_121 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 3 31 = true := boot7_17_bo_121_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_122_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 6 37 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_122 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 6 37 = true := boot7_17_bo_122_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_123_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 24 49 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_123 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 24 49 = true := boot7_17_bo_123_pl.down

theorem boot7_17_bc_124 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 2 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_99 boot7_17_bo_107

theorem boot7_17_bc_125 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 3 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_124 boot7_17_bo_108

theorem boot7_17_bc_126 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 5 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_125 boot7_17_bo_116

theorem boot7_17_bc_127 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 6 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_126 boot7_17_bo_117

theorem boot7_17_bc_128 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 9 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_127 boot7_17_bo_121

theorem boot7_17_bc_129 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 15 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_128 boot7_17_bo_122

theorem boot7_17_bc_130 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 22491 41040) 39 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_129 boot7_17_bo_123

theorem boot7_17_b8_98 : bootstrap (caseMinM case7_17) (caseMult case7_17) 8 (case7_17.q+2) 22491 41040 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_130

theorem boot7_17_BL1h1_97 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 22491 || (bootBody case7_17) 22491 41040) = true := or_right_true boot7_17_b8_98

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_134_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 382347 699960) 5 19 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_134 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 382347 699960) 5 19 = true := boot7_17_bo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_135_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 382347 699960) 34 29 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_135 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 382347 699960) 34 29 = true := boot7_17_bo_135_pl.down

theorem boot7_17_bc_136 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 382347 699960) 39 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_134 boot7_17_bo_135

theorem boot7_17_b8_133 : bootstrap (caseMinM case7_17) (caseMult case7_17) 8 (case7_17.q+2) 382347 699960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_136

theorem boot7_17_BL1h1_132 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 382347 || (bootBody case7_17) 382347 699960) = true := or_right_true boot7_17_b8_133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_BL1h2_137_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 28 382347 699960 2280 = true) := ⟨by decide +kernel⟩
theorem boot7_17_BL1h2_137 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 28 382347 699960 2280 = true := boot7_17_BL1h2_137_pl.down

theorem boot7_17_BL1h2_131 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 29 22491 41040 2280 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL1h1_132 boot7_17_BL1h2_137

theorem boot7_17_BL1_96 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 30 1323 2280 2280 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL1h1_97 boot7_17_BL1h2_131

theorem boot7_17_BL0h1_95 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1323 || (bootQ case7_17) 1323 2280) = true := or_right_true boot7_17_BL1_96

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_143_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 5 19 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_143 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 5 19 = true := boot7_17_bo_143_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_144_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 16 29 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_144 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 16 29 = true := boot7_17_bo_144_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_bo_145_pl : PLift (testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 18 61 = true) := ⟨by decide +kernel⟩
theorem boot7_17_bo_145 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 18 61 = true := boot7_17_bo_145_pl.down

theorem boot7_17_bc_146 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 21 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bo_143 boot7_17_bo_144

theorem boot7_17_bc_147 : testOdd (bootStepPred (caseMinM case7_17) (caseMult case7_17) 7 157437 288000) 39 19 = true := testOdd_split_eq (by decide) (by decide) boot7_17_bc_146 boot7_17_bo_145

theorem boot7_17_b8_142 : bootstrap (caseMinM case7_17) (caseMult case7_17) 8 (case7_17.q+2) 157437 288000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_17_bc_147

theorem boot7_17_BL1h1_141 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (bootBody case7_17) 157437 288000) = true := or_right_true boot7_17_b8_142

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_BL1h2_148_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 29 157437 288000 16000 = true) := ⟨by decide +kernel⟩
theorem boot7_17_BL1h2_148 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 29 157437 288000 16000 = true := boot7_17_BL1h2_148_pl.down

theorem boot7_17_BL1_140 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL1h1_141 boot7_17_BL1h2_148

theorem boot7_17_BL0h1_139 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 9261 || (bootQ case7_17) 9261 16000) = true := or_right_true boot7_17_BL1_140

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_BL1h1_152_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1102059 || (bootBody case7_17) 1102059 2016720) = true) := ⟨by decide +kernel⟩
theorem boot7_17_BL1h1_152 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1102059 || (bootBody case7_17) 1102059 2016720) = true := boot7_17_BL1h1_152_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_BL1h2_153_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 29 1102059 2016720 112040 = true) := ⟨by decide +kernel⟩
theorem boot7_17_BL1h2_153 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 29 1102059 2016720 112040 = true := boot7_17_BL1h2_153_pl.down

theorem boot7_17_BL1_151 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (bootBody case7_17) 30 64827 112040 112040 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL1h1_152 boot7_17_BL1h2_153

theorem boot7_17_BL0h1_150 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 64827 || (bootQ case7_17) 64827 112040) = true := or_right_true boot7_17_BL1_151

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_17_BL0h2_154_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (bootQ case7_17) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem boot7_17_BL0h2_154 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (bootQ case7_17) 26 64827 112040 40 = true := boot7_17_BL0h2_154_pl.down

theorem boot7_17_BL0h2_149 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (bootQ case7_17) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL0h1_150 boot7_17_BL0h2_154

theorem boot7_17_BL0h2_138 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (bootQ case7_17) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL0h1_139 boot7_17_BL0h2_149

theorem boot7_17_BL0h2_94 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (bootQ case7_17) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL0h1_95 boot7_17_BL0h2_138

theorem boot7_17_btop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (bootQ case7_17) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_17_BL0h1_2 boot7_17_BL0h2_94

theorem boot7_17 : scanBoot case7_17 = true := boot7_17_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (gapBody case7_17 2) 3213 5760) = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (gapBody case7_17 2) 3213 5760) = true := gap7_17_2_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_12_pl : PLift (testOdd (walkStepPred 2 10 1 1037799 1964800) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_12 : testOdd (walkStepPred 2 10 1 1037799 1964800) 5 21 = true := gap7_17_2_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_17_pl : PLift (testOdd (walkStepPred 2 9 0 32171769 62873600) 42 43 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_17 : testOdd (walkStepPred 2 9 0 32171769 62873600) 42 43 = true := gap7_17_2_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_18_pl : PLift (testOdd (walkStepPred 2 9 0 32171769 62873600) 47 127 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_18 : testOdd (walkStepPred 2 9 0 32171769 62873600) 47 127 = true := gap7_17_2_wo_18_pl.down

theorem gap7_17_2_wc_19 : testOdd (walkStepPred 2 9 0 32171769 62873600) 89 43 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wo_17 gap7_17_2_wo_18

theorem gap7_17_2_wk_16 : walk 2 10 0 (31+2) 32171769 62873600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_2_wc_19

theorem gap7_17_2_wh1_15 : (Nat.ble ((10^21-1)/31+1) 32171769 || walk 2 10 0 (31+2) 32171769 62873600) = true := or_right_true gap7_17_2_wk_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wh2_20_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 2 10 0 (31+2)) 29 32171769 62873600 1964800 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wh2_20 : powLoop 31 ((10^21-1)/31+1) (walk 2 10 0 (31+2)) 29 32171769 62873600 1964800 = true := gap7_17_2_wh2_20_pl.down

theorem gap7_17_2_wp31_14 : powLoop 31 ((10^21-1)/31+1) (walk 2 10 0 (31+2)) 30 1037799 1964800 1964800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_wh1_15 gap7_17_2_wh2_20

theorem gap7_17_2_wo_13 : testOdd (walkStepPred 2 10 1 1037799 1964800) 1 31 = true := testOdd_one (or_right_true gap7_17_2_wp31_14)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_21_pl : PLift (testOdd (walkStepPred 2 10 1 1037799 1964800) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_21 : testOdd (walkStepPred 2 10 1 1037799 1964800) 8 33 = true := gap7_17_2_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_22_pl : PLift (testOdd (walkStepPred 2 10 1 1037799 1964800) 27 49 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_22 : testOdd (walkStepPred 2 10 1 1037799 1964800) 27 49 = true := gap7_17_2_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_23_pl : PLift (testOdd (walkStepPred 2 10 1 1037799 1964800) 15 103 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_23 : testOdd (walkStepPred 2 10 1 1037799 1964800) 15 103 = true := gap7_17_2_wo_23_pl.down

theorem gap7_17_2_wc_24 : testOdd (walkStepPred 2 10 1 1037799 1964800) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wo_12 gap7_17_2_wo_13

theorem gap7_17_2_wc_25 : testOdd (walkStepPred 2 10 1 1037799 1964800) 14 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wc_24 gap7_17_2_wo_21

theorem gap7_17_2_wc_26 : testOdd (walkStepPred 2 10 1 1037799 1964800) 41 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wc_25 gap7_17_2_wo_22

theorem gap7_17_2_wc_27 : testOdd (walkStepPred 2 10 1 1037799 1964800) 56 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wc_26 gap7_17_2_wo_23

theorem gap7_17_2_wk_11 : walk 2 11 1 (19+2) 1037799 1964800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_2_wc_27

theorem gap7_17_2_wh1_10 : (Nat.ble ((10^21-1)/19+1) 1037799 || walk 2 11 1 (19+2) 1037799 1964800) = true := or_right_true gap7_17_2_wk_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wh2_28_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 2 11 1 (19+2)) 29 1037799 1964800 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wh2_28 : powLoop 19 ((10^21-1)/19+1) (walk 2 11 1 (19+2)) 29 1037799 1964800 98240 = true := gap7_17_2_wh2_28_pl.down

theorem gap7_17_2_wp19_9 : powLoop 19 ((10^21-1)/19+1) (walk 2 11 1 (19+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_wh1_10 gap7_17_2_wh2_28

theorem gap7_17_2_wo_8 : testOdd (walkStepPred 2 11 2 54621 98240) 1 19 = true := testOdd_one (or_right_true gap7_17_2_wp19_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_29_pl : PLift (testOdd (walkStepPred 2 11 2 54621 98240) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_29 : testOdd (walkStepPred 2 11 2 54621 98240) 5 21 = true := gap7_17_2_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_30_pl : PLift (testOdd (walkStepPred 2 11 2 54621 98240) 3 31 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_30 : testOdd (walkStepPred 2 11 2 54621 98240) 3 31 = true := gap7_17_2_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_31_pl : PLift (testOdd (walkStepPred 2 11 2 54621 98240) 22 37 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_31 : testOdd (walkStepPred 2 11 2 54621 98240) 22 37 = true := gap7_17_2_wo_31_pl.down

theorem gap7_17_2_wc_32 : testOdd (walkStepPred 2 11 2 54621 98240) 6 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wo_8 gap7_17_2_wo_29

theorem gap7_17_2_wc_33 : testOdd (walkStepPred 2 11 2 54621 98240) 9 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wc_32 gap7_17_2_wo_30

theorem gap7_17_2_wc_34 : testOdd (walkStepPred 2 11 2 54621 98240) 31 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wc_33 gap7_17_2_wo_31

theorem gap7_17_2_w12_7 : walk 2 12 2 (case7_17.q+2) 54621 98240 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_2_wc_34

theorem gap7_17_2_GL1h1_6 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 54621 || (gapBody case7_17 2) 54621 98240) = true := or_right_true (or_right_true gap7_17_2_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL1h2_35_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 28 54621 98240 320 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL1h2_35 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 28 54621 98240 320 = true := gap7_17_2_GL1h2_35_pl.down

theorem gap7_17_2_GL1h2_5 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 29 3213 5760 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL1h1_6 gap7_17_2_GL1h2_35

theorem gap7_17_2_GL1_3 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL1h1_4 gap7_17_2_GL1h2_5

theorem gap7_17_2_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 189 || (gapQ case7_17 2) 189 320) = true := or_right_true gap7_17_2_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL0h1_37_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1323 || (gapQ case7_17 2) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL0h1_37 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1323 || (gapQ case7_17 2) 1323 2280) = true := gap7_17_2_GL0h1_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL1h1_41_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (gapBody case7_17 2) 157437 288000) = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL1h1_41 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (gapBody case7_17 2) 157437 288000) = true := gap7_17_2_GL1h1_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_45_pl : PLift (testOdd (walkStepPred 2 11 2 2676429 4912000) 6 19 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_45 : testOdd (walkStepPred 2 11 2 2676429 4912000) 6 19 = true := gap7_17_2_wo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_wo_46_pl : PLift (testOdd (walkStepPred 2 11 2 2676429 4912000) 30 31 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_wo_46 : testOdd (walkStepPred 2 11 2 2676429 4912000) 30 31 = true := gap7_17_2_wo_46_pl.down

theorem gap7_17_2_wc_47 : testOdd (walkStepPred 2 11 2 2676429 4912000) 36 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_2_wo_45 gap7_17_2_wo_46

theorem gap7_17_2_w12_44 : walk 2 12 2 (case7_17.q+2) 2676429 4912000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_2_wc_47

theorem gap7_17_2_GL1h1_43 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 2676429 || (gapBody case7_17 2) 2676429 4912000) = true := or_right_true (or_right_true gap7_17_2_w12_44)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL1h2_48_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 28 2676429 4912000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL1h2_48 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 28 2676429 4912000 16000 = true := gap7_17_2_GL1h2_48_pl.down

theorem gap7_17_2_GL1h2_42 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 29 157437 288000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL1h1_43 gap7_17_2_GL1h2_48

theorem gap7_17_2_GL1_40 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 2) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL1h1_41 gap7_17_2_GL1h2_42

theorem gap7_17_2_GL0h1_39 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 9261 || (gapQ case7_17 2) 9261 16000) = true := or_right_true gap7_17_2_GL1_40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL0h1_50_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 64827 || (gapQ case7_17 2) 64827 112040) = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL0h1_50 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 64827 || (gapQ case7_17 2) 64827 112040) = true := gap7_17_2_GL0h1_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_2_GL0h2_51_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 2) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_17_2_GL0h2_51 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 2) 26 64827 112040 40 = true := gap7_17_2_GL0h2_51_pl.down

theorem gap7_17_2_GL0h2_49 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 2) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL0h1_50 gap7_17_2_GL0h2_51

theorem gap7_17_2_GL0h2_38 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 2) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL0h1_39 gap7_17_2_GL0h2_49

theorem gap7_17_2_GL0h2_36 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 2) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL0h1_37 gap7_17_2_GL0h2_38

theorem gap7_17_2_gtop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 2) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_2_GL0h1_2 gap7_17_2_GL0h2_36

theorem gap7_17_2 : scanGap case7_17 2 = true := gap7_17_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_5_gtop_1_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 5) 30 27 40 40 = true) := ⟨by decide +kernel⟩
theorem gap7_17_5_gtop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 5) 30 27 40 40 = true := gap7_17_5_gtop_1_pl.down

theorem gap7_17_5 : scanGap case7_17 5 = true := gap7_17_5_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (gapBody case7_17 6) 3213 5760) = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (gapBody case7_17 6) 3213 5760) = true := gap7_17_6_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_12_pl : PLift (testOdd (walkStepPred 6 10 1 1037799 1964800) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_12 : testOdd (walkStepPred 6 10 1 1037799 1964800) 1 21 = true := gap7_17_6_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_17_pl : PLift (testOdd (walkStepPred 6 9 0 23869377 47155200) 94 81 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_17 : testOdd (walkStepPred 6 9 0 23869377 47155200) 94 81 = true := gap7_17_6_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_18_pl : PLift (testOdd (walkStepPred 6 9 0 23869377 47155200) 71 269 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_18 : testOdd (walkStepPred 6 9 0 23869377 47155200) 71 269 = true := gap7_17_6_wo_18_pl.down

theorem gap7_17_6_wc_19 : testOdd (walkStepPred 6 9 0 23869377 47155200) 165 81 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_17 gap7_17_6_wo_18

theorem gap7_17_6_wk_16 : walk 6 10 0 (23+2) 23869377 47155200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_19

theorem gap7_17_6_wh1_15 : (Nat.ble ((10^21-1)/23+1) 23869377 || walk 6 10 0 (23+2) 23869377 47155200) = true := or_right_true gap7_17_6_wk_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_20_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 6 10 0 (23+2)) 29 23869377 47155200 1964800 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_20 : powLoop 23 ((10^21-1)/23+1) (walk 6 10 0 (23+2)) 29 23869377 47155200 1964800 = true := gap7_17_6_wh2_20_pl.down

theorem gap7_17_6_wp23_14 : powLoop 23 ((10^21-1)/23+1) (walk 6 10 0 (23+2)) 30 1037799 1964800 1964800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_15 gap7_17_6_wh2_20

theorem gap7_17_6_wo_13 : testOdd (walkStepPred 6 10 1 1037799 1964800) 1 23 = true := testOdd_one (or_right_true gap7_17_6_wp23_14)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_21_pl : PLift (testOdd (walkStepPred 6 10 1 1037799 1964800) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_21 : testOdd (walkStepPred 6 10 1 1037799 1964800) 2 25 = true := gap7_17_6_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_26_pl : PLift (testOdd (walkStepPred 6 9 0 30096171 58944000) 54 49 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_26 : testOdd (walkStepPred 6 9 0 30096171 58944000) 54 49 = true := gap7_17_6_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_27_pl : PLift (testOdd (walkStepPred 6 9 0 30096171 58944000) 44 157 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_27 : testOdd (walkStepPred 6 9 0 30096171 58944000) 44 157 = true := gap7_17_6_wo_27_pl.down

theorem gap7_17_6_wc_28 : testOdd (walkStepPred 6 9 0 30096171 58944000) 98 49 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_26 gap7_17_6_wo_27

theorem gap7_17_6_wk_25 : walk 6 10 0 (29+2) 30096171 58944000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_28

theorem gap7_17_6_wh1_24 : (Nat.ble ((10^21-1)/29+1) 30096171 || walk 6 10 0 (29+2) 30096171 58944000) = true := or_right_true gap7_17_6_wk_25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_29_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 6 10 0 (29+2)) 29 30096171 58944000 1964800 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_29 : powLoop 29 ((10^21-1)/29+1) (walk 6 10 0 (29+2)) 29 30096171 58944000 1964800 = true := gap7_17_6_wh2_29_pl.down

theorem gap7_17_6_wp29_23 : powLoop 29 ((10^21-1)/29+1) (walk 6 10 0 (29+2)) 30 1037799 1964800 1964800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_24 gap7_17_6_wh2_29

theorem gap7_17_6_wo_22 : testOdd (walkStepPred 6 10 1 1037799 1964800) 1 29 = true := testOdd_one (or_right_true gap7_17_6_wp29_23)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_34_pl : PLift (testOdd (walkStepPred 6 9 0 32171769 62873600) 15 43 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_34 : testOdd (walkStepPred 6 9 0 32171769 62873600) 15 43 = true := gap7_17_6_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_35_pl : PLift (testOdd (walkStepPred 6 9 0 32171769 62873600) 74 73 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_35 : testOdd (walkStepPred 6 9 0 32171769 62873600) 74 73 = true := gap7_17_6_wo_35_pl.down

theorem gap7_17_6_wc_36 : testOdd (walkStepPred 6 9 0 32171769 62873600) 89 43 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_34 gap7_17_6_wo_35

theorem gap7_17_6_wk_33 : walk 6 10 0 (31+2) 32171769 62873600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_36

theorem gap7_17_6_wh1_32 : (Nat.ble ((10^21-1)/31+1) 32171769 || walk 6 10 0 (31+2) 32171769 62873600) = true := or_right_true gap7_17_6_wk_33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_37_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 32171769 62873600 1964800 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_37 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 32171769 62873600 1964800 = true := gap7_17_6_wh2_37_pl.down

theorem gap7_17_6_wp31_31 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 30 1037799 1964800 1964800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_32 gap7_17_6_wh2_37

theorem gap7_17_6_wo_30 : testOdd (walkStepPred 6 10 1 1037799 1964800) 1 31 = true := testOdd_one (or_right_true gap7_17_6_wp31_31)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_38_pl : PLift (testOdd (walkStepPred 6 10 1 1037799 1964800) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_38 : testOdd (walkStepPred 6 10 1 1037799 1964800) 7 33 = true := gap7_17_6_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_39_pl : PLift (testOdd (walkStepPred 6 10 1 1037799 1964800) 3 47 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_39 : testOdd (walkStepPred 6 10 1 1037799 1964800) 3 47 = true := gap7_17_6_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_40_pl : PLift (testOdd (walkStepPred 6 10 1 1037799 1964800) 12 53 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_40 : testOdd (walkStepPred 6 10 1 1037799 1964800) 12 53 = true := gap7_17_6_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_41_pl : PLift (testOdd (walkStepPred 6 10 1 1037799 1964800) 28 77 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_41 : testOdd (walkStepPred 6 10 1 1037799 1964800) 28 77 = true := gap7_17_6_wo_41_pl.down

theorem gap7_17_6_wc_42 : testOdd (walkStepPred 6 10 1 1037799 1964800) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_12 gap7_17_6_wo_13

theorem gap7_17_6_wc_43 : testOdd (walkStepPred 6 10 1 1037799 1964800) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_42 gap7_17_6_wo_21

theorem gap7_17_6_wc_44 : testOdd (walkStepPred 6 10 1 1037799 1964800) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_43 gap7_17_6_wo_22

theorem gap7_17_6_wc_45 : testOdd (walkStepPred 6 10 1 1037799 1964800) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_44 gap7_17_6_wo_30

theorem gap7_17_6_wc_46 : testOdd (walkStepPred 6 10 1 1037799 1964800) 13 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_45 gap7_17_6_wo_38

theorem gap7_17_6_wc_47 : testOdd (walkStepPred 6 10 1 1037799 1964800) 16 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_46 gap7_17_6_wo_39

theorem gap7_17_6_wc_48 : testOdd (walkStepPred 6 10 1 1037799 1964800) 28 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_47 gap7_17_6_wo_40

theorem gap7_17_6_wc_49 : testOdd (walkStepPred 6 10 1 1037799 1964800) 56 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_48 gap7_17_6_wo_41

theorem gap7_17_6_wk_11 : walk 6 11 1 (19+2) 1037799 1964800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_49

theorem gap7_17_6_wh1_10 : (Nat.ble ((10^21-1)/19+1) 1037799 || walk 6 11 1 (19+2) 1037799 1964800) = true := or_right_true gap7_17_6_wk_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh1_51_pl : PLift ((Nat.ble ((10^21-1)/19+1) 19718181 || walk 6 11 1 (19+2) 19718181 37429440) = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh1_51 : (Nat.ble ((10^21-1)/19+1) 19718181 || walk 6 11 1 (19+2) 19718181 37429440) = true := gap7_17_6_wh1_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_52_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 28 19718181 37429440 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_52 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 28 19718181 37429440 98240 = true := gap7_17_6_wh2_52_pl.down

theorem gap7_17_6_wh2_50 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 1037799 1964800 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_51 gap7_17_6_wh2_52

theorem gap7_17_6_wp19_9 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_10 gap7_17_6_wh2_50

theorem gap7_17_6_wo_8 : testOdd (walkStepPred 6 11 2 54621 98240) 1 19 = true := testOdd_one (or_right_true gap7_17_6_wp19_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_53_pl : PLift (testOdd (walkStepPred 6 11 2 54621 98240) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_53 : testOdd (walkStepPred 6 11 2 54621 98240) 1 21 = true := gap7_17_6_wo_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_58_pl : PLift (testOdd (walkStepPred 6 10 1 1256283 2357760) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_58 : testOdd (walkStepPred 6 10 1 1256283 2357760) 3 25 = true := gap7_17_6_wo_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_59_pl : PLift (testOdd (walkStepPred 6 10 1 1256283 2357760) 3 31 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_59 : testOdd (walkStepPred 6 10 1 1256283 2357760) 3 31 = true := gap7_17_6_wo_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_60_pl : PLift (testOdd (walkStepPred 6 10 1 1256283 2357760) 6 37 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_60 : testOdd (walkStepPred 6 10 1 1256283 2357760) 6 37 = true := gap7_17_6_wo_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_61_pl : PLift (testOdd (walkStepPred 6 10 1 1256283 2357760) 35 49 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_61 : testOdd (walkStepPred 6 10 1 1256283 2357760) 35 49 = true := gap7_17_6_wo_61_pl.down

theorem gap7_17_6_wc_62 : testOdd (walkStepPred 6 10 1 1256283 2357760) 6 25 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_58 gap7_17_6_wo_59

theorem gap7_17_6_wc_63 : testOdd (walkStepPred 6 10 1 1256283 2357760) 12 25 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_62 gap7_17_6_wo_60

theorem gap7_17_6_wc_64 : testOdd (walkStepPred 6 10 1 1256283 2357760) 47 25 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_63 gap7_17_6_wo_61

theorem gap7_17_6_wk_57 : walk 6 11 1 (23+2) 1256283 2357760 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_64

theorem gap7_17_6_wh1_56 : (Nat.ble ((10^21-1)/23+1) 1256283 || walk 6 11 1 (23+2) 1256283 2357760) = true := or_right_true gap7_17_6_wk_57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_65_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 29 1256283 2357760 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_65 : powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 29 1256283 2357760 98240 = true := gap7_17_6_wh2_65_pl.down

theorem gap7_17_6_wp23_55 : powLoop 23 ((10^21-1)/23+1) (walk 6 11 1 (23+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_56 gap7_17_6_wh2_65

theorem gap7_17_6_wo_54 : testOdd (walkStepPred 6 11 2 54621 98240) 1 23 = true := testOdd_one (or_right_true gap7_17_6_wp23_55)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_66_pl : PLift (testOdd (walkStepPred 6 11 2 54621 98240) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_66 : testOdd (walkStepPred 6 11 2 54621 98240) 2 25 = true := gap7_17_6_wo_66_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_71_pl : PLift (testOdd (walkStepPred 6 10 1 1584009 2947200) 6 31 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_71 : testOdd (walkStepPred 6 10 1 1584009 2947200) 6 31 = true := gap7_17_6_wo_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_72_pl : PLift (testOdd (walkStepPred 6 10 1 1584009 2947200) 31 43 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_72 : testOdd (walkStepPred 6 10 1 1584009 2947200) 31 43 = true := gap7_17_6_wo_72_pl.down

theorem gap7_17_6_wc_73 : testOdd (walkStepPred 6 10 1 1584009 2947200) 37 31 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_71 gap7_17_6_wo_72

theorem gap7_17_6_wk_70 : walk 6 11 1 (29+2) 1584009 2947200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_73

theorem gap7_17_6_wh1_69 : (Nat.ble ((10^21-1)/29+1) 1584009 || walk 6 11 1 (29+2) 1584009 2947200) = true := or_right_true gap7_17_6_wk_70

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_74_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 29 1584009 2947200 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_74 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 29 1584009 2947200 98240 = true := gap7_17_6_wh2_74_pl.down

theorem gap7_17_6_wp29_68 : powLoop 29 ((10^21-1)/29+1) (walk 6 11 1 (29+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_69 gap7_17_6_wh2_74

theorem gap7_17_6_wo_67 : testOdd (walkStepPred 6 11 2 54621 98240) 1 29 = true := testOdd_one (or_right_true gap7_17_6_wp29_68)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_79_pl : PLift (testOdd (walkStepPred 6 10 1 1693251 3143680) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_79 : testOdd (walkStepPred 6 10 1 1693251 3143680) 8 33 = true := gap7_17_6_wo_79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_80_pl : PLift (testOdd (walkStepPred 6 10 1 1693251 3143680) 25 49 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_80 : testOdd (walkStepPred 6 10 1 1693251 3143680) 25 49 = true := gap7_17_6_wo_80_pl.down

theorem gap7_17_6_wc_81 : testOdd (walkStepPred 6 10 1 1693251 3143680) 33 33 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_79 gap7_17_6_wo_80

theorem gap7_17_6_wk_78 : walk 6 11 1 (31+2) 1693251 3143680 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_81

theorem gap7_17_6_wh1_77 : (Nat.ble ((10^21-1)/31+1) 1693251 || walk 6 11 1 (31+2) 1693251 3143680) = true := or_right_true gap7_17_6_wk_78

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_82_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 1693251 3143680 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_82 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 1693251 3143680 98240 = true := gap7_17_6_wh2_82_pl.down

theorem gap7_17_6_wp31_76 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_77 gap7_17_6_wh2_82

theorem gap7_17_6_wo_75 : testOdd (walkStepPred 6 11 2 54621 98240) 1 31 = true := testOdd_one (or_right_true gap7_17_6_wp31_76)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_83_pl : PLift (testOdd (walkStepPred 6 11 2 54621 98240) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_83 : testOdd (walkStepPred 6 11 2 54621 98240) 5 33 = true := gap7_17_6_wo_83_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_84_pl : PLift (testOdd (walkStepPred 6 11 2 54621 98240) 8 43 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_84 : testOdd (walkStepPred 6 11 2 54621 98240) 8 43 = true := gap7_17_6_wo_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_85_pl : PLift (testOdd (walkStepPred 6 11 2 54621 98240) 11 59 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_85 : testOdd (walkStepPred 6 11 2 54621 98240) 11 59 = true := gap7_17_6_wo_85_pl.down

theorem gap7_17_6_wc_86 : testOdd (walkStepPred 6 11 2 54621 98240) 2 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_8 gap7_17_6_wo_53

theorem gap7_17_6_wc_87 : testOdd (walkStepPred 6 11 2 54621 98240) 3 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_86 gap7_17_6_wo_54

theorem gap7_17_6_wc_88 : testOdd (walkStepPred 6 11 2 54621 98240) 5 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_87 gap7_17_6_wo_66

theorem gap7_17_6_wc_89 : testOdd (walkStepPred 6 11 2 54621 98240) 6 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_88 gap7_17_6_wo_67

theorem gap7_17_6_wc_90 : testOdd (walkStepPred 6 11 2 54621 98240) 7 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_89 gap7_17_6_wo_75

theorem gap7_17_6_wc_91 : testOdd (walkStepPred 6 11 2 54621 98240) 12 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_90 gap7_17_6_wo_83

theorem gap7_17_6_wc_92 : testOdd (walkStepPred 6 11 2 54621 98240) 20 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_91 gap7_17_6_wo_84

theorem gap7_17_6_wc_93 : testOdd (walkStepPred 6 11 2 54621 98240) 31 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_92 gap7_17_6_wo_85

theorem gap7_17_6_w12_7 : walk 6 12 2 (case7_17.q+2) 54621 98240 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_93

theorem gap7_17_6_GL1h1_6 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 54621 || (gapBody case7_17 6) 54621 98240) = true := or_right_true (or_right_true gap7_17_6_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h1_95_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 928557 || (gapBody case7_17 6) 928557 1670400) = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h1_95 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 928557 || (gapBody case7_17 6) 928557 1670400) = true := gap7_17_6_GL1h1_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_99_pl : PLift (testOdd (walkStepPred 6 11 2 15785469 28397120) 5 19 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_99 : testOdd (walkStepPred 6 11 2 15785469 28397120) 5 19 = true := gap7_17_6_wo_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_100_pl : PLift (testOdd (walkStepPred 6 11 2 15785469 28397120) 21 29 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_100 : testOdd (walkStepPred 6 11 2 15785469 28397120) 21 29 = true := gap7_17_6_wo_100_pl.down

theorem gap7_17_6_wc_101 : testOdd (walkStepPred 6 11 2 15785469 28397120) 26 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_99 gap7_17_6_wo_100

theorem gap7_17_6_w12_98 : walk 6 12 2 (case7_17.q+2) 15785469 28397120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_101

theorem gap7_17_6_GL1h1_97 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 15785469 || (gapBody case7_17 6) 15785469 28397120) = true := or_right_true (or_right_true gap7_17_6_w12_98)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h2_102_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 26 15785469 28397120 320 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h2_102 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 26 15785469 28397120 320 = true := gap7_17_6_GL1h2_102_pl.down

theorem gap7_17_6_GL1h2_96 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 27 928557 1670400 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_97 gap7_17_6_GL1h2_102

theorem gap7_17_6_GL1h2_94 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 54621 98240 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_95 gap7_17_6_GL1h2_96

theorem gap7_17_6_GL1h2_5 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 29 3213 5760 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_6 gap7_17_6_GL1h2_94

theorem gap7_17_6_GL1_3 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_4 gap7_17_6_GL1h2_5

theorem gap7_17_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 189 || (gapQ case7_17 6) 189 320) = true := or_right_true gap7_17_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h1_106_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 22491 || (gapBody case7_17 6) 22491 41040) = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h1_106 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 22491 || (gapBody case7_17 6) 22491 41040) = true := gap7_17_6_GL1h1_106_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_110_pl : PLift (testOdd (walkStepPred 6 11 2 382347 699960) 6 19 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_110 : testOdd (walkStepPred 6 11 2 382347 699960) 6 19 = true := gap7_17_6_wo_110_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_111_pl : PLift (testOdd (walkStepPred 6 11 2 382347 699960) 3 31 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_111 : testOdd (walkStepPred 6 11 2 382347 699960) 3 31 = true := gap7_17_6_wo_111_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_112_pl : PLift (testOdd (walkStepPred 6 11 2 382347 699960) 11 37 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_112 : testOdd (walkStepPred 6 11 2 382347 699960) 11 37 = true := gap7_17_6_wo_112_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_113_pl : PLift (testOdd (walkStepPred 6 11 2 382347 699960) 19 59 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_113 : testOdd (walkStepPred 6 11 2 382347 699960) 19 59 = true := gap7_17_6_wo_113_pl.down

theorem gap7_17_6_wc_114 : testOdd (walkStepPred 6 11 2 382347 699960) 9 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_110 gap7_17_6_wo_111

theorem gap7_17_6_wc_115 : testOdd (walkStepPred 6 11 2 382347 699960) 20 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_114 gap7_17_6_wo_112

theorem gap7_17_6_wc_116 : testOdd (walkStepPred 6 11 2 382347 699960) 39 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_115 gap7_17_6_wo_113

theorem gap7_17_6_w12_109 : walk 6 12 2 (case7_17.q+2) 382347 699960 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_116

theorem gap7_17_6_GL1h1_108 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 382347 || (gapBody case7_17 6) 382347 699960) = true := or_right_true (or_right_true gap7_17_6_w12_109)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h2_117_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 382347 699960 2280 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h2_117 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 382347 699960 2280 = true := gap7_17_6_GL1h2_117_pl.down

theorem gap7_17_6_GL1h2_107 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 29 22491 41040 2280 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_108 gap7_17_6_GL1h2_117

theorem gap7_17_6_GL1_105 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 30 1323 2280 2280 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_106 gap7_17_6_GL1h2_107

theorem gap7_17_6_GL0h1_104 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1323 || (gapQ case7_17 6) 1323 2280) = true := or_right_true gap7_17_6_GL1_105

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h1_121_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (gapBody case7_17 6) 157437 288000) = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h1_121 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (gapBody case7_17 6) 157437 288000) = true := gap7_17_6_GL1h1_121_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_129_pl : PLift (testOdd (walkStepPred 6 10 1 50852151 98240000) 31 29 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_129 : testOdd (walkStepPred 6 10 1 50852151 98240000) 31 29 = true := gap7_17_6_wo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_130_pl : PLift (testOdd (walkStepPred 6 10 1 50852151 98240000) 45 91 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_130 : testOdd (walkStepPred 6 10 1 50852151 98240000) 45 91 = true := gap7_17_6_wo_130_pl.down

theorem gap7_17_6_wc_131 : testOdd (walkStepPred 6 10 1 50852151 98240000) 76 29 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_129 gap7_17_6_wo_130

theorem gap7_17_6_wk_128 : walk 6 11 1 (19+2) 50852151 98240000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_131

theorem gap7_17_6_wh1_127 : (Nat.ble ((10^21-1)/19+1) 50852151 || walk 6 11 1 (19+2) 50852151 98240000) = true := or_right_true gap7_17_6_wk_128

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wh2_132_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 50852151 98240000 4912000 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wh2_132 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 50852151 98240000 4912000 = true := gap7_17_6_wh2_132_pl.down

theorem gap7_17_6_wp19_126 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 2676429 4912000 4912000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_wh1_127 gap7_17_6_wh2_132

theorem gap7_17_6_wo_125 : testOdd (walkStepPred 6 11 2 2676429 4912000) 1 19 = true := testOdd_one (or_right_true gap7_17_6_wp19_126)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_133_pl : PLift (testOdd (walkStepPred 6 11 2 2676429 4912000) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_133 : testOdd (walkStepPred 6 11 2 2676429 4912000) 4 21 = true := gap7_17_6_wo_133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_134_pl : PLift (testOdd (walkStepPred 6 11 2 2676429 4912000) 4 29 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_134 : testOdd (walkStepPred 6 11 2 2676429 4912000) 4 29 = true := gap7_17_6_wo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_135_pl : PLift (testOdd (walkStepPred 6 11 2 2676429 4912000) 27 37 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_135 : testOdd (walkStepPred 6 11 2 2676429 4912000) 27 37 = true := gap7_17_6_wo_135_pl.down

theorem gap7_17_6_wc_136 : testOdd (walkStepPred 6 11 2 2676429 4912000) 5 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_125 gap7_17_6_wo_133

theorem gap7_17_6_wc_137 : testOdd (walkStepPred 6 11 2 2676429 4912000) 9 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_136 gap7_17_6_wo_134

theorem gap7_17_6_wc_138 : testOdd (walkStepPred 6 11 2 2676429 4912000) 36 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_137 gap7_17_6_wo_135

theorem gap7_17_6_w12_124 : walk 6 12 2 (case7_17.q+2) 2676429 4912000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_138

theorem gap7_17_6_GL1h1_123 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 2676429 || (gapBody case7_17 6) 2676429 4912000) = true := or_right_true (or_right_true gap7_17_6_w12_124)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h2_139_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 2676429 4912000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h2_139 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 2676429 4912000 16000 = true := gap7_17_6_GL1h2_139_pl.down

theorem gap7_17_6_GL1h2_122 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 29 157437 288000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_123 gap7_17_6_GL1h2_139

theorem gap7_17_6_GL1_120 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_121 gap7_17_6_GL1h2_122

theorem gap7_17_6_GL0h1_119 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 9261 || (gapQ case7_17 6) 9261 16000) = true := or_right_true gap7_17_6_GL1_120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h1_143_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1102059 || (gapBody case7_17 6) 1102059 2016720) = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h1_143 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1102059 || (gapBody case7_17 6) 1102059 2016720) = true := gap7_17_6_GL1h1_143_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_147_pl : PLift (testOdd (walkStepPred 6 11 2 18735003 34396280) 2 19 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_147 : testOdd (walkStepPred 6 11 2 18735003 34396280) 2 19 = true := gap7_17_6_wo_147_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_148_pl : PLift (testOdd (walkStepPred 6 11 2 18735003 34396280) 7 23 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_148 : testOdd (walkStepPred 6 11 2 18735003 34396280) 7 23 = true := gap7_17_6_wo_148_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_wo_149_pl : PLift (testOdd (walkStepPred 6 11 2 18735003 34396280) 27 37 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_wo_149 : testOdd (walkStepPred 6 11 2 18735003 34396280) 27 37 = true := gap7_17_6_wo_149_pl.down

theorem gap7_17_6_wc_150 : testOdd (walkStepPred 6 11 2 18735003 34396280) 9 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wo_147 gap7_17_6_wo_148

theorem gap7_17_6_wc_151 : testOdd (walkStepPred 6 11 2 18735003 34396280) 36 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_6_wc_150 gap7_17_6_wo_149

theorem gap7_17_6_w12_146 : walk 6 12 2 (case7_17.q+2) 18735003 34396280 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_6_wc_151

theorem gap7_17_6_GL1h1_145 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 18735003 || (gapBody case7_17 6) 18735003 34396280) = true := or_right_true (or_right_true gap7_17_6_w12_146)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL1h2_152_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 18735003 34396280 112040 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL1h2_152 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 28 18735003 34396280 112040 = true := gap7_17_6_GL1h2_152_pl.down

theorem gap7_17_6_GL1h2_144 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 29 1102059 2016720 112040 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_145 gap7_17_6_GL1h2_152

theorem gap7_17_6_GL1_142 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 6) 30 64827 112040 112040 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL1h1_143 gap7_17_6_GL1h2_144

theorem gap7_17_6_GL0h1_141 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 64827 || (gapQ case7_17 6) 64827 112040) = true := or_right_true gap7_17_6_GL1_142

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_6_GL0h2_153_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 6) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_17_6_GL0h2_153 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 6) 26 64827 112040 40 = true := gap7_17_6_GL0h2_153_pl.down

theorem gap7_17_6_GL0h2_140 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 6) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL0h1_141 gap7_17_6_GL0h2_153

theorem gap7_17_6_GL0h2_118 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 6) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL0h1_119 gap7_17_6_GL0h2_140

theorem gap7_17_6_GL0h2_103 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 6) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL0h1_104 gap7_17_6_GL0h2_118

theorem gap7_17_6_gtop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_6_GL0h1_2 gap7_17_6_GL0h2_103

theorem gap7_17_6 : scanGap case7_17 6 = true := gap7_17_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (gapBody case7_17 14) 3213 5760) = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 3213 || (gapBody case7_17 14) 3213 5760) = true := gap7_17_14_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_12_pl : PLift (testOdd (walkStepPred 14 10 1 1037799 1964800) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_12 : testOdd (walkStepPred 14 10 1 1037799 1964800) 5 21 = true := gap7_17_14_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_17_pl : PLift (testOdd (walkStepPred 14 9 0 32171769 62873600) 24 43 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_17 : testOdd (walkStepPred 14 9 0 32171769 62873600) 24 43 = true := gap7_17_14_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_18_pl : PLift (testOdd (walkStepPred 14 9 0 32171769 62873600) 65 91 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_18 : testOdd (walkStepPred 14 9 0 32171769 62873600) 65 91 = true := gap7_17_14_wo_18_pl.down

theorem gap7_17_14_wc_19 : testOdd (walkStepPred 14 9 0 32171769 62873600) 89 43 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wo_17 gap7_17_14_wo_18

theorem gap7_17_14_wk_16 : walk 14 10 0 (31+2) 32171769 62873600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_14_wc_19

theorem gap7_17_14_wh1_15 : (Nat.ble ((10^21-1)/31+1) 32171769 || walk 14 10 0 (31+2) 32171769 62873600) = true := or_right_true gap7_17_14_wk_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wh2_20_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 14 10 0 (31+2)) 29 32171769 62873600 1964800 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wh2_20 : powLoop 31 ((10^21-1)/31+1) (walk 14 10 0 (31+2)) 29 32171769 62873600 1964800 = true := gap7_17_14_wh2_20_pl.down

theorem gap7_17_14_wp31_14 : powLoop 31 ((10^21-1)/31+1) (walk 14 10 0 (31+2)) 30 1037799 1964800 1964800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_wh1_15 gap7_17_14_wh2_20

theorem gap7_17_14_wo_13 : testOdd (walkStepPred 14 10 1 1037799 1964800) 1 31 = true := testOdd_one (or_right_true gap7_17_14_wp31_14)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_21_pl : PLift (testOdd (walkStepPred 14 10 1 1037799 1964800) 8 33 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_21 : testOdd (walkStepPred 14 10 1 1037799 1964800) 8 33 = true := gap7_17_14_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_22_pl : PLift (testOdd (walkStepPred 14 10 1 1037799 1964800) 15 49 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_22 : testOdd (walkStepPred 14 10 1 1037799 1964800) 15 49 = true := gap7_17_14_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_23_pl : PLift (testOdd (walkStepPred 14 10 1 1037799 1964800) 27 79 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_23 : testOdd (walkStepPred 14 10 1 1037799 1964800) 27 79 = true := gap7_17_14_wo_23_pl.down

theorem gap7_17_14_wc_24 : testOdd (walkStepPred 14 10 1 1037799 1964800) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wo_12 gap7_17_14_wo_13

theorem gap7_17_14_wc_25 : testOdd (walkStepPred 14 10 1 1037799 1964800) 14 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_24 gap7_17_14_wo_21

theorem gap7_17_14_wc_26 : testOdd (walkStepPred 14 10 1 1037799 1964800) 29 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_25 gap7_17_14_wo_22

theorem gap7_17_14_wc_27 : testOdd (walkStepPred 14 10 1 1037799 1964800) 56 21 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_26 gap7_17_14_wo_23

theorem gap7_17_14_wk_11 : walk 14 11 1 (19+2) 1037799 1964800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_14_wc_27

theorem gap7_17_14_wh1_10 : (Nat.ble ((10^21-1)/19+1) 1037799 || walk 14 11 1 (19+2) 1037799 1964800) = true := or_right_true gap7_17_14_wk_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wh2_28_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 14 11 1 (19+2)) 29 1037799 1964800 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wh2_28 : powLoop 19 ((10^21-1)/19+1) (walk 14 11 1 (19+2)) 29 1037799 1964800 98240 = true := gap7_17_14_wh2_28_pl.down

theorem gap7_17_14_wp19_9 : powLoop 19 ((10^21-1)/19+1) (walk 14 11 1 (19+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_wh1_10 gap7_17_14_wh2_28

theorem gap7_17_14_wo_8 : testOdd (walkStepPred 14 11 2 54621 98240) 1 19 = true := testOdd_one (or_right_true gap7_17_14_wp19_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_29_pl : PLift (testOdd (walkStepPred 14 11 2 54621 98240) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_29 : testOdd (walkStepPred 14 11 2 54621 98240) 1 21 = true := gap7_17_14_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wh1_32_pl : PLift ((Nat.ble ((10^21-1)/23+1) 1256283 || walk 14 11 1 (23+2) 1256283 2357760) = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wh1_32 : (Nat.ble ((10^21-1)/23+1) 1256283 || walk 14 11 1 (23+2) 1256283 2357760) = true := gap7_17_14_wh1_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wh1_34_pl : PLift ((Nat.ble ((10^21-1)/23+1) 28894509 || walk 14 11 1 (23+2) 28894509 54326720) = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wh1_34 : (Nat.ble ((10^21-1)/23+1) 28894509 || walk 14 11 1 (23+2) 28894509 54326720) = true := gap7_17_14_wh1_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wh2_35_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 28 28894509 54326720 98240 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wh2_35 : powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 28 28894509 54326720 98240 = true := gap7_17_14_wh2_35_pl.down

theorem gap7_17_14_wh2_33 : powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 29 1256283 2357760 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_wh1_34 gap7_17_14_wh2_35

theorem gap7_17_14_wp23_31 : powLoop 23 ((10^21-1)/23+1) (walk 14 11 1 (23+2)) 30 54621 98240 98240 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_wh1_32 gap7_17_14_wh2_33

theorem gap7_17_14_wo_30 : testOdd (walkStepPred 14 11 2 54621 98240) 1 23 = true := testOdd_one (or_right_true gap7_17_14_wp23_31)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_36_pl : PLift (testOdd (walkStepPred 14 11 2 54621 98240) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_36 : testOdd (walkStepPred 14 11 2 54621 98240) 3 25 = true := gap7_17_14_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_37_pl : PLift (testOdd (walkStepPred 14 11 2 54621 98240) 3 31 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_37 : testOdd (walkStepPred 14 11 2 54621 98240) 3 31 = true := gap7_17_14_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_38_pl : PLift (testOdd (walkStepPred 14 11 2 54621 98240) 12 37 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_38 : testOdd (walkStepPred 14 11 2 54621 98240) 12 37 = true := gap7_17_14_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_39_pl : PLift (testOdd (walkStepPred 14 11 2 54621 98240) 10 61 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_39 : testOdd (walkStepPred 14 11 2 54621 98240) 10 61 = true := gap7_17_14_wo_39_pl.down

theorem gap7_17_14_wc_40 : testOdd (walkStepPred 14 11 2 54621 98240) 2 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wo_8 gap7_17_14_wo_29

theorem gap7_17_14_wc_41 : testOdd (walkStepPred 14 11 2 54621 98240) 3 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_40 gap7_17_14_wo_30

theorem gap7_17_14_wc_42 : testOdd (walkStepPred 14 11 2 54621 98240) 6 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_41 gap7_17_14_wo_36

theorem gap7_17_14_wc_43 : testOdd (walkStepPred 14 11 2 54621 98240) 9 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_42 gap7_17_14_wo_37

theorem gap7_17_14_wc_44 : testOdd (walkStepPred 14 11 2 54621 98240) 21 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_43 gap7_17_14_wo_38

theorem gap7_17_14_wc_45 : testOdd (walkStepPred 14 11 2 54621 98240) 31 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wc_44 gap7_17_14_wo_39

theorem gap7_17_14_w12_7 : walk 14 12 2 (case7_17.q+2) 54621 98240 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_14_wc_45

theorem gap7_17_14_GL1h1_6 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 54621 || (gapBody case7_17 14) 54621 98240) = true := or_right_true (or_right_true gap7_17_14_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL1h2_46_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 28 54621 98240 320 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL1h2_46 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 28 54621 98240 320 = true := gap7_17_14_GL1h2_46_pl.down

theorem gap7_17_14_GL1h2_5 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 29 3213 5760 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL1h1_6 gap7_17_14_GL1h2_46

theorem gap7_17_14_GL1_3 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL1h1_4 gap7_17_14_GL1h2_5

theorem gap7_17_14_GL0h1_2 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 189 || (gapQ case7_17 14) 189 320) = true := or_right_true gap7_17_14_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL0h1_48_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1323 || (gapQ case7_17 14) 1323 2280) = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL0h1_48 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 1323 || (gapQ case7_17 14) 1323 2280) = true := gap7_17_14_GL0h1_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL1h1_52_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (gapBody case7_17 14) 157437 288000) = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL1h1_52 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 157437 || (gapBody case7_17 14) 157437 288000) = true := gap7_17_14_GL1h1_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_56_pl : PLift (testOdd (walkStepPred 14 11 2 2676429 4912000) 5 19 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_56 : testOdd (walkStepPred 14 11 2 2676429 4912000) 5 19 = true := gap7_17_14_wo_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_wo_57_pl : PLift (testOdd (walkStepPred 14 11 2 2676429 4912000) 31 29 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_wo_57 : testOdd (walkStepPred 14 11 2 2676429 4912000) 31 29 = true := gap7_17_14_wo_57_pl.down

theorem gap7_17_14_wc_58 : testOdd (walkStepPred 14 11 2 2676429 4912000) 36 19 = true := testOdd_split_eq (by decide) (by decide) gap7_17_14_wo_56 gap7_17_14_wo_57

theorem gap7_17_14_w12_55 : walk 14 12 2 (case7_17.q+2) 2676429 4912000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_17_14_wc_58

theorem gap7_17_14_GL1h1_54 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 2676429 || (gapBody case7_17 14) 2676429 4912000) = true := or_right_true (or_right_true gap7_17_14_w12_55)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL1h2_59_pl : PLift (powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 28 2676429 4912000 16000 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL1h2_59 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 28 2676429 4912000 16000 = true := gap7_17_14_GL1h2_59_pl.down

theorem gap7_17_14_GL1h2_53 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 29 157437 288000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL1h1_54 gap7_17_14_GL1h2_59

theorem gap7_17_14_GL1_51 : powLoop case7_17.q ((10^21-1)/(case7_17.q^2)+1) (gapBody case7_17 14) 30 9261 16000 16000 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL1h1_52 gap7_17_14_GL1h2_53

theorem gap7_17_14_GL0h1_50 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 9261 || (gapQ case7_17 14) 9261 16000) = true := or_right_true gap7_17_14_GL1_51

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL0h1_61_pl : PLift ((Nat.ble ((10^21-1)/(case7_17.q^2)+1) 64827 || (gapQ case7_17 14) 64827 112040) = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL0h1_61 : (Nat.ble ((10^21-1)/(case7_17.q^2)+1) 64827 || (gapQ case7_17 14) 64827 112040) = true := gap7_17_14_GL0h1_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_14_GL0h2_62_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 14) 26 64827 112040 40 = true) := ⟨by decide +kernel⟩
theorem gap7_17_14_GL0h2_62 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 14) 26 64827 112040 40 = true := gap7_17_14_GL0h2_62_pl.down

theorem gap7_17_14_GL0h2_60 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 14) 27 9261 16000 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL0h1_61 gap7_17_14_GL0h2_62

theorem gap7_17_14_GL0h2_49 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 14) 28 1323 2280 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL0h1_50 gap7_17_14_GL0h2_60

theorem gap7_17_14_GL0h2_47 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 14) 29 189 320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL0h1_48 gap7_17_14_GL0h2_49

theorem gap7_17_14_gtop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 14) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_17_14_GL0h1_2 gap7_17_14_GL0h2_47

theorem gap7_17_14 : scanGap case7_17 14 = true := gap7_17_14_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_15_gtop_1_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 15) 30 27 40 40 = true) := ⟨by decide +kernel⟩
theorem gap7_17_15_gtop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 15) 30 27 40 40 = true := gap7_17_15_gtop_1_pl.down

theorem gap7_17_15 : scanGap case7_17 15 = true := gap7_17_15_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_17_23_gtop_1_pl : PLift (powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 23) 30 27 40 40 = true) := ⟨by decide +kernel⟩
theorem gap7_17_23_gtop_1 : powLoop case7_17.p ((10^21-1)/(case7_17.q^2)+1) (gapQ case7_17 23) 30 27 40 40 = true := gap7_17_23_gtop_1_pl.down

theorem gap7_17_23 : scanGap case7_17 23 = true := gap7_17_23_gtop_1

theorem scan7_17 : ScanOK case7_17 := ⟨boot7_17, fun z hz => by
  simp only [case7_17, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap7_17_2
  · exact gap7_17_5
  · exact gap7_17_6
  · exact gap7_17_14
  · exact gap7_17_15
  · exact gap7_17_23
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed7_17, scan7_17⟩, by simp⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro b q exp3 hn5b h7b hn11b hn13b h17b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b h7b hn11b hn13b h17b bound odd abundant primitive card)
