import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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

def caseMult (C : Case) : ℕ := if isTight C then 12 else 48

def caseMinM (C : Case) : ℕ := if isTight C then 5265 else 5265

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))


def stepCap (capT z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  ((Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) &&
   (let d := 2*m - s
    let a := s / d + 1
    let lo := max q a
    Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (min capT (ceiling m (a+1) 12)) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walkCap (capT z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => stepCap capT z minRem (walk z k (minRem - 1)) q m s


def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q^2+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 405 726 121

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q^2+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walkCap 510 z 12 2 (C.q+2) m s) 29 405 726 121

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
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walkCap 510 z 12 2 (C.q+2) m s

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

theorem walkCap_from_testOdd {capT z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((min capT (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k minRem m s) count start = true) :
    walkCap capT z (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (min capT (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walkCap stepCap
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


theorem powers2_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5 ≤ p) (ep : 2 ≤ e) (mp : 0 < m) (capH : cap ≤ 10^21) (ub : m * p ^ e < cap)
    (ok : powLoop p cap f 29 (m * p) (s * p + s) s = true) : f (m * p ^ e) (s * powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5 ^ 31 ≤ m * p ^ e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0 < p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬ 5 ^ 31 < 10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k := 29) (d := 1) (f := f) (by omega) (by omega) (by omega) ub
  rwa [pow_one, show s * powerSum p 1 = s * p + s by simp [powerSum]; ring]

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

theorem walkCap_sound {capT z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walkCap capT z (k + 1) minRem b m s = true) (ht_lt : t < capT)
    (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k+1)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  have ep := fit.2.2.2.2.1
  have tp := fit.2.2.1.pos
  have bt := fit.1
  have tl := fit.2.2.2.2.2
  have minpow := power_min fit
  have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
  simp only [walkCap,stepCap,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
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
    have next := range_sound ok fit.2.2.2.1 ll (lt_min ht_lt up)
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
    exact walk_sound child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
      (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) zp tl rep (by omega) (by omega) lt'
      (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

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
  lower : 5 ≤ C.p ∧ 13 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 22
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 13 ≤ C.q) ∧ g ≤ 22 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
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

private theorem super_tight_reserve {C : Case} {p B : ℕ} (sc : Scaled C B)
    (hp : p.Prime) (ht : isTight C = true) (hsm : ∀ z ∈ C.gaps, z ≤ 22) (pl : C.q+2≤p)
    (hmin : 4455 ≤ B) (size : 12*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases hbig : 22 < p
  · have htg : ∀ z ∈ C.gaps, z + 1 ∉ C.gaps := by
      intro z hz
      have h := List.all_eq_true.mp ht z hz
      exact (by simpa [decide_eq_true_eq] using h : z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps).2
    intro z le
    have ub : 3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    obtain ⟨i, hi, out⟩ : ∃ i ∈ List.range 2, z/p - 2 + i ∉ C.gaps := by
      by_cases h : z/p - 2 ∈ C.gaps
      · exact ⟨1, by decide, htg _ h⟩
      · exact ⟨0, by decide, h⟩
    have hi' := List.mem_range.mp hi
    have vmin : 1 * p ≤ (2 - i) * p := Nat.mul_le_mul_right p (by omega)
    have vmax : (2 - i) * p ≤ 2 * p := Nat.mul_le_mul_right p (by omega)
    have rem := Nat.mod_lt z hp.pos
    obtain ⟨n, hbn, cov⟩ := sc
    have htiny : ∀ w ∈ C.gaps, w < p := fun w hw => by have := hsm w hw; omega
    obtain ⟨T, sub, eq⟩ := cov (z%p + (2 - i)*p) (by omega) (fun h => by have := htiny _ h; omega)
    refine ⟨2 - i, by omega, ?_, T, sub, ?_, eq⟩
    · rwa [show z/p - (2 - i) = z/p - 2 + i by omega]
    · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)
  · exact tight_reserve sc hp ht pl (by omega) nd

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases ht : isTight C = true
  · have hmult : caseMult C = 12 := by simp [caseMult, ht]
    have hmin : caseMinM C = 5265 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
    exact super_tight_reserve sc hp ht (fun z hz => by have := hm.small z hz; omega) pl (by omega) size.2 nd
  · have hmult : caseMult C = 48 := by simp [caseMult, ht]
    have hmin : caseMinM C = 5265 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
    by_cases h : 13 < p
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

def case5_13 : Case := ⟨5,13,[2, 7, 11]⟩
def casesList := [case5_13]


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

theorem chooseCase {p' q' : ℕ} (hcond : p' = 5) (hq_eq : q' = 13) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case5_13, List.mem_cons_self, hcond, hq_eq⟩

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
    (hp5 : C.p = 5) (hi2 : 2 ≤ i) (jp : 0 < j)
    (lt : 3^4*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^4*C.p^i*C.q^j
    let s := powerSum 3 4*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walkCap 510 z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^4*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ok1' : powLoop C.p ((10^21-1)/C.q^2+1) (fun m s => powers C.q ((10^21-1)/C.q^2+1) m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (3^4 * C.p) (powerSum 3 4 * C.p + powerSum 3 4) (powerSum 3 4) = true := by
    have h0 := ok.1; unfold scanBoot at h0; rw [hp5] at h0 ⊢
    simpa [show (3^4 * 5 : ℕ) = 405 by decide, show powerSum 3 4 * 5 + powerSum 3 4 = 726 by decide, show powerSum 3 4 = 121 by decide] using h0
  have b₁ := powers2_sound pl hi2 (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok1'
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have ok2' : powLoop C.p ((10^21-1)/C.q^2+1) (fun m s => powers C.q ((10^21-1)/C.q^2+1) m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walkCap 510 z 12 2 (C.q+2) m s) 29 (3^4 * C.p) (powerSum 3 4 * C.p + powerSum 3 4) (powerSum 3 4) = true := by
    have h0 := ok.2 z hz; unfold scanGap at h0; rw [hp5] at h0 ⊢
    simpa [show (3^4 * 5 : ℕ) = 405 by decide, show powerSum 3 4 * 5 + powerSum 3 4 = 726 by decide, show powerSum 3 4 = 121 by decide] using h0
  have g₁ := powers2_sound pl hi2 (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok2'
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (hp5 : C.p = 5) (hi2 : 2 ≤ i) (ip : 0 < i) (jp : 0 < j) (ht_lt : t < 510)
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
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK hp5 hi2 jp cap
  have init := first_lift (a:=4) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v : 81 ≤ 3^4 := by decide
    have h : 5265 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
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
  exact walkCap_sound (checks z gap mod4 gd) ht_lt ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 4)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hq_eq : q = 13) (hi2 : 2 ≤ i) (ht_lt : t < 510) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim aeq coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have hq11 : 11 ≤ q := by omega
    have fit11 : TailFits 11 ((q,j)::(t,e)::xs) := ⟨hq11, fit.2.2.2.2.2.2⟩
    have ub11 := pMin_le fit11
    have ld : 13 ≤ ((q,j)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h11 := (pMin_mono_length (by decide : 1 ≤ 11) ld).trans ub11
    have hp5' : 5 ≤ p ^ i := (by omega : 5 ≤ p).trans (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
    have hmul : 5 * pMin 11 13 ≤ number ((p,i)::(q,j)::(t,e)::xs) := by
      rw [number_cons]; exact Nat.mul_le_mul hp5' h11
    exact (by decide +kernel : ¬ 5 * pMin 11 13 ≤ 12345679012345679012) (hmul.trans cap)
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
  have r := apply_case hm hc pp qp pq (by simp [casesList] at mem; rw [mem]; rfl) hi2 ip jp ht_lt tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 4) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (h13b : 13 ∣ b) (h25b : 25 ∣ b) (hsm : ∃ r ∈ b.primeFactors, 13 < r ∧ r < 510)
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
      clear h5b h13b; omega
  have hi2 : 2 ≤ i := by
    have h5q : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨by decide, h5b, bp⟩)
    have hmem : (p, i) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hfi : i = n.factorization p := (mem_primeCoordinates.mp hmem).2
    rw [hp_eq] at hfi
    have hn5 : n.factorization 5 = b.factorization 5 := by
      dsimp only [n]
      rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization, Finsupp.add_apply]
      simp [h5q.ne]
    have h25' : 5 ^ 2 ∣ b := by simpa using h25b
    have hge2 : 2 ≤ b.factorization 5 := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization bp).mp h25'
    omega
  have ht_lt : t < 510 := by
    obtain ⟨r, hrmem, hr13, hrlt⟩ := hsm
    have hrpr : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hrdvd : r ∣ n := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hrmem) q
    have hrpm : (r, n.factorization r) ∈ (t, e) :: ys := by
      have h : (r, n.factorization r) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrpr, hrdvd, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change r = 3 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change r = p at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; change r = v at this; omega
          · exact h
    rcases List.mem_cons.mp hrpm with h | h
    · have := congrArg Prod.fst h; change r = t at this; omega
    · have htr : t < r := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).1 _ h
      omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq hi2 ht_lt single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed5_13_pl : PLift (Seeded case5_13) := ⟨
  start (g:=11) (k:=61) (n:=1494) (last:=27)
    (L:=[1, 3, 5, 9, 13, 15, 27]) (D:=[39, 45, 65, 81, 117, 135, 195, 351, 405]) (by decide +kernel)⟩
theorem seed5_13 : Seeded case5_13 := seed5_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_6_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 187 15 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_6 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 187 15 = true := boot5_13_bo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_11_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 391 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_11 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 391 = true := boot5_13_bo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_12_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 2791 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_12 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 2791 = true := boot5_13_bo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_13_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 5191 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_13 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 5191 = true := boot5_13_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_14_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 7591 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_14 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 7591 = true := boot5_13_bo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 9991 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_15 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 9991 = true := boot5_13_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 12391 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_16 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 12391 = true := boot5_13_bo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_17_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 14791 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_17 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 14791 = true := boot5_13_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_18_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 17191 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_18 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 1200 17191 = true := boot5_13_bo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_19_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 947 19591 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_19 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 947 19591 = true := boot5_13_bo_19_pl.down

theorem boot5_13_bc_20 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 2400 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_11 boot5_13_bo_12

theorem boot5_13_bc_21 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 3600 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_20 boot5_13_bo_13

theorem boot5_13_bc_22 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 4800 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_21 boot5_13_bo_14

theorem boot5_13_bc_23 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 6000 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_22 boot5_13_bo_15

theorem boot5_13_bc_24 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 7200 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_23 boot5_13_bo_16

theorem boot5_13_bc_25 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 8400 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_24 boot5_13_bo_17

theorem boot5_13_bc_26 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 9600 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_25 boot5_13_bo_18

theorem boot5_13_bc_27 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10240425 20480460) 10547 391 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_26 boot5_13_bo_19

theorem boot5_13_bt_10 : bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (389+2) 10240425 20480460 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_27

theorem boot5_13_bh1_9 : (Nat.ble 220000000000 10240425 || bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (389+2) 10240425 20480460) = true := or_right_true boot5_13_bt_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bh2_28_pl : PLift (powLoop 389 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (389+2)) 29 10240425 20480460 52514 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bh2_28 : powLoop 389 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (389+2)) 29 10240425 20480460 52514 = true := boot5_13_bh2_28_pl.down

theorem boot5_13_bp389_8 : powLoop 389 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (389+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_bh1_9 boot5_13_bh2_28

theorem boot5_13_bo_7 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 389 = true := testOdd_one (or_right_true boot5_13_bp389_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_29_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 391 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_29 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 391 = true := boot5_13_bo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_34_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 399 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_34 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 399 = true := boot5_13_bo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_35_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 2799 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_35 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 2799 = true := boot5_13_bo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_36_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 5199 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_36 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 5199 = true := boot5_13_bo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_37_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 7599 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_37 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 7599 = true := boot5_13_bo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_38_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 9999 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_38 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 9999 = true := boot5_13_bo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_39_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 12399 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_39 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 12399 = true := boot5_13_bo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_40_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 14799 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_40 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 14799 = true := boot5_13_bo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_41_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 17199 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_41 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 1200 17199 = true := boot5_13_bo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_42_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 726 19599 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_42 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 726 19599 = true := boot5_13_bo_42_pl.down

theorem boot5_13_bc_43 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 2400 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_34 boot5_13_bo_35

theorem boot5_13_bc_44 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 3600 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_43 boot5_13_bo_36

theorem boot5_13_bc_45 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 4800 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_44 boot5_13_bo_37

theorem boot5_13_bc_46 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 6000 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_45 boot5_13_bo_38

theorem boot5_13_bc_47 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 7200 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_46 boot5_13_bo_39

theorem boot5_13_bc_48 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 8400 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_47 boot5_13_bo_40

theorem boot5_13_bc_49 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 9600 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_48 boot5_13_bo_41

theorem boot5_13_bc_50 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10451025 20900572) 10326 399 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_49 boot5_13_bo_42

theorem boot5_13_bt_33 : bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (397+2) 10451025 20900572 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_50

theorem boot5_13_bh1_32 : (Nat.ble 220000000000 10451025 || bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (397+2) 10451025 20900572) = true := or_right_true boot5_13_bt_33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bh2_51_pl : PLift (powLoop 397 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (397+2)) 29 10451025 20900572 52514 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bh2_51 : powLoop 397 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (397+2)) 29 10451025 20900572 52514 = true := boot5_13_bh2_51_pl.down

theorem boot5_13_bp397_31 : powLoop 397 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (397+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_bh1_32 boot5_13_bh2_51

theorem boot5_13_bo_30 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 397 = true := testOdd_one (or_right_true boot5_13_bp397_31)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_52_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 399 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_52 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 399 = true := boot5_13_bo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_57_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 403 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_57 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 403 = true := boot5_13_bo_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_58_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 2803 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_58 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 2803 = true := boot5_13_bo_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_59_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 5203 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_59 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 5203 = true := boot5_13_bo_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_60_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 7603 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_60 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 7603 = true := boot5_13_bo_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_61_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 10003 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_61 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 10003 = true := boot5_13_bo_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_62_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 12403 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_62 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 12403 = true := boot5_13_bo_62_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_63_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 14803 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_63 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 14803 = true := boot5_13_bo_63_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_64_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 17203 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_64 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 1200 17203 = true := boot5_13_bo_64_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_65_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 619 19603 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_65 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 619 19603 = true := boot5_13_bo_65_pl.down

theorem boot5_13_bc_66 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 2400 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_57 boot5_13_bo_58

theorem boot5_13_bc_67 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 3600 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_66 boot5_13_bo_59

theorem boot5_13_bc_68 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 4800 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_67 boot5_13_bo_60

theorem boot5_13_bc_69 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 6000 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_68 boot5_13_bo_61

theorem boot5_13_bc_70 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 7200 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_69 boot5_13_bo_62

theorem boot5_13_bc_71 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 8400 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_70 boot5_13_bo_63

theorem boot5_13_bc_72 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 9600 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_71 boot5_13_bo_64

theorem boot5_13_bc_73 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10556325 21110628) 10219 403 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_72 boot5_13_bo_65

theorem boot5_13_bt_56 : bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (401+2) 10556325 21110628 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_73

theorem boot5_13_bh1_55 : (Nat.ble 220000000000 10556325 || bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (401+2) 10556325 21110628) = true := or_right_true boot5_13_bt_56

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bh2_74_pl : PLift (powLoop 401 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (401+2)) 29 10556325 21110628 52514 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bh2_74 : powLoop 401 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (401+2)) 29 10556325 21110628 52514 = true := boot5_13_bh2_74_pl.down

theorem boot5_13_bp401_54 : powLoop 401 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (401+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_bh1_55 boot5_13_bh2_74

theorem boot5_13_bo_53 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 401 = true := testOdd_one (or_right_true boot5_13_bp401_54)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_75_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 403 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_75 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 403 = true := boot5_13_bo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_80_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 411 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_80 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 411 = true := boot5_13_bo_80_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_81_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 2811 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_81 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 2811 = true := boot5_13_bo_81_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_82_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 5211 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_82 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 5211 = true := boot5_13_bo_82_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_83_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 7611 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_83 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 7611 = true := boot5_13_bo_83_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_84_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 10011 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_84 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 10011 = true := boot5_13_bo_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_85_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 12411 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_85 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 12411 = true := boot5_13_bo_85_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_86_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 14811 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_86 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 14811 = true := boot5_13_bo_86_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_87_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 17211 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_87 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 1200 17211 = true := boot5_13_bo_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_88_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 411 19611 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_88 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 411 19611 = true := boot5_13_bo_88_pl.down

theorem boot5_13_bc_89 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 2400 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_80 boot5_13_bo_81

theorem boot5_13_bc_90 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 3600 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_89 boot5_13_bo_82

theorem boot5_13_bc_91 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 4800 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_90 boot5_13_bo_83

theorem boot5_13_bc_92 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 6000 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_91 boot5_13_bo_84

theorem boot5_13_bc_93 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 7200 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_92 boot5_13_bo_85

theorem boot5_13_bc_94 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 8400 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_93 boot5_13_bo_86

theorem boot5_13_bc_95 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 9600 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_94 boot5_13_bo_87

theorem boot5_13_bc_96 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 6 10766925 21530740) 10011 411 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_95 boot5_13_bo_88

theorem boot5_13_bt_79 : bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (409+2) 10766925 21530740 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_96

theorem boot5_13_bh1_78 : (Nat.ble 220000000000 10766925 || bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (409+2) 10766925 21530740) = true := or_right_true boot5_13_bt_79

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bh2_97_pl : PLift (powLoop 409 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (409+2)) 29 10766925 21530740 52514 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bh2_97 : powLoop 409 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (409+2)) 29 10766925 21530740 52514 = true := boot5_13_bh2_97_pl.down

theorem boot5_13_bp409_77 : powLoop 409 220000000000 (bootstrap (caseMinM case5_13) (caseMult case5_13) 7 (409+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_bh1_78 boot5_13_bh2_97

theorem boot5_13_bo_76 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 409 = true := testOdd_one (or_right_true boot5_13_bp409_77)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_98_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 5 411 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_98 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 5 411 = true := boot5_13_bo_98_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_99_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 5 421 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_99 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 5 421 = true := boot5_13_bo_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_100_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 431 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_100 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 1 431 = true := boot5_13_bo_100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_101_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 433 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_101 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 433 = true := boot5_13_bo_101_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_102_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 5 439 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_102 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 5 439 = true := boot5_13_bo_102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_103_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 6 449 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_103 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 6 449 = true := boot5_13_bo_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_104_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 461 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_104 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 3 461 = true := boot5_13_bo_104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_105_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 12 467 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_105 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 12 467 = true := boot5_13_bo_105_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_106_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 9 491 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_106 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 9 491 = true := boot5_13_bo_106_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_107_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 19 509 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_107 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 19 509 = true := boot5_13_bo_107_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_108_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 15 547 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_108 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 15 547 = true := boot5_13_bo_108_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_109_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 18 577 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_109 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 18 577 = true := boot5_13_bo_109_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_110_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 17 613 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_110 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 17 613 = true := boot5_13_bo_110_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_111_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 18 647 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_111 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 18 647 = true := boot5_13_bo_111_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_112_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 25 683 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_112 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 25 683 = true := boot5_13_bo_112_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_113_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 18 733 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_113 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 18 733 = true := boot5_13_bo_113_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_114_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 769 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_114 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 769 = true := boot5_13_bo_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_115_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 823 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_115 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 823 = true := boot5_13_bo_115_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_116_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 32 877 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_116 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 32 877 = true := boot5_13_bo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_117_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 36 941 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_117 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 36 941 = true := boot5_13_bo_117_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_118_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 37 1013 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_118 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 37 1013 = true := boot5_13_bo_118_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_119_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 47 1087 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_119 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 47 1087 = true := boot5_13_bo_119_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_120_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 54 1181 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_120 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 54 1181 = true := boot5_13_bo_120_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_121_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 75 1289 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_121 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 75 1289 = true := boot5_13_bo_121_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_122_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 91 1439 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_122 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 91 1439 = true := boot5_13_bo_122_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_123_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 160 1621 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_123 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 160 1621 = true := boot5_13_bo_123_pl.down

theorem boot5_13_bc_124 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 188 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_6 boot5_13_bo_7

theorem boot5_13_bc_125 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 191 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_124 boot5_13_bo_29

theorem boot5_13_bc_126 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 192 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_125 boot5_13_bo_30

theorem boot5_13_bc_127 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 193 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_126 boot5_13_bo_52

theorem boot5_13_bc_128 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 194 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_127 boot5_13_bo_53

theorem boot5_13_bc_129 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 197 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_128 boot5_13_bo_75

theorem boot5_13_bc_130 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 198 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_129 boot5_13_bo_76

theorem boot5_13_bc_131 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 203 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_130 boot5_13_bo_98

theorem boot5_13_bc_132 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 208 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_131 boot5_13_bo_99

theorem boot5_13_bc_133 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 209 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_132 boot5_13_bo_100

theorem boot5_13_bc_134 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 212 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_133 boot5_13_bo_101

theorem boot5_13_bc_135 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 217 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_134 boot5_13_bo_102

theorem boot5_13_bc_136 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 223 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_135 boot5_13_bo_103

theorem boot5_13_bc_137 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 226 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_136 boot5_13_bo_104

theorem boot5_13_bc_138 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 238 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_137 boot5_13_bo_105

theorem boot5_13_bc_139 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 247 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_138 boot5_13_bo_106

theorem boot5_13_bc_140 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 266 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_139 boot5_13_bo_107

theorem boot5_13_bc_141 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 281 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_140 boot5_13_bo_108

theorem boot5_13_bc_142 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 299 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_141 boot5_13_bo_109

theorem boot5_13_bc_143 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 316 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_142 boot5_13_bo_110

theorem boot5_13_bc_144 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 334 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_143 boot5_13_bo_111

theorem boot5_13_bc_145 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 359 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_144 boot5_13_bo_112

theorem boot5_13_bc_146 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 377 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_145 boot5_13_bo_113

theorem boot5_13_bc_147 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 404 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_146 boot5_13_bo_114

theorem boot5_13_bc_148 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 431 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_147 boot5_13_bo_115

theorem boot5_13_bc_149 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 463 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_148 boot5_13_bo_116

theorem boot5_13_bc_150 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 499 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_149 boot5_13_bo_117

theorem boot5_13_bc_151 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 536 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_150 boot5_13_bo_118

theorem boot5_13_bc_152 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 583 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_151 boot5_13_bo_119

theorem boot5_13_bc_153 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 637 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_152 boot5_13_bo_120

theorem boot5_13_bc_154 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 712 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_153 boot5_13_bo_121

theorem boot5_13_bc_155 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 803 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_154 boot5_13_bo_122

theorem boot5_13_bc_156 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 963 15 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_155 boot5_13_bo_123

theorem boot5_13_b8_5 : bootstrap (caseMinM case5_13) (caseMult case5_13) 8 (case5_13.q+2) 26325 52514 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_156

theorem boot5_13_BL1h1_4 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 26325 || (bootBody case5_13) 26325 52514) = true := or_right_true boot5_13_b8_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_BL1h2_157_pl : PLift (powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 29 26325 52514 3751 = true) := ⟨by decide +kernel⟩
theorem boot5_13_BL1h2_157 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 29 26325 52514 3751 = true := boot5_13_BL1h2_157_pl.down

theorem boot5_13_BL1_3 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 30 2025 3751 3751 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_BL1h1_4 boot5_13_BL1h2_157

theorem boot5_13_BL0h1_2 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 2025 || (bootQ case5_13) 2025 3751) = true := or_right_true boot5_13_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_BL0h2_158_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 28 2025 3751 121 = true) := ⟨by decide +kernel⟩
theorem boot5_13_BL0h2_158 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 28 2025 3751 121 = true := boot5_13_BL0h2_158_pl.down

theorem boot5_13_btop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 29 405 726 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_BL0h1_2 boot5_13_BL0h2_158

theorem boot5_13 : scanBoot case5_13 = true := boot5_13_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_6_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 1 387 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_6 : testOdd (walkStepPred 2 11 2 26325 52514) 1 387 = true := gap5_13_2_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh1_9_pl : PLift ((Nat.ble ((10^21-1)/389+1) 10240425 || walk 2 11 1 (389+2) 10240425 20480460) = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh1_9 : (Nat.ble ((10^21-1)/389+1) 10240425 || walk 2 11 1 (389+2) 10240425 20480460) = true := gap5_13_2_wh1_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_13_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 80317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_13 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 80317 = true := gap5_13_2_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_14_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 82717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_14 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 82717 = true := gap5_13_2_wo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_15_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 85117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_15 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 85117 = true := gap5_13_2_wo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_16_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 87517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_16 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 87517 = true := gap5_13_2_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_17_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 89917 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_17 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 89917 = true := gap5_13_2_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_18_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 92317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_18 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 92317 = true := gap5_13_2_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_19_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 94717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_19 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 94717 = true := gap5_13_2_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_20_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 97117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_20 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 97117 = true := gap5_13_2_wo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_21_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 99517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_21 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 99517 = true := gap5_13_2_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_22_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 101917 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_22 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 101917 = true := gap5_13_2_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_23_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 104317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_23 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 104317 = true := gap5_13_2_wo_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_24_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 106717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_24 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 106717 = true := gap5_13_2_wo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_25_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 109117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_25 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 109117 = true := gap5_13_2_wo_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_26_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 111517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_26 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 111517 = true := gap5_13_2_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_27_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 113917 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_27 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 113917 = true := gap5_13_2_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_28_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 116317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_28 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 116317 = true := gap5_13_2_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_29_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 118717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_29 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 118717 = true := gap5_13_2_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_30_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 121117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_30 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 121117 = true := gap5_13_2_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_31_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 123517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_31 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 123517 = true := gap5_13_2_wo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_32_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 125917 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_32 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 125917 = true := gap5_13_2_wo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_33_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 128317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_33 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 128317 = true := gap5_13_2_wo_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_34_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 130717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_34 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 130717 = true := gap5_13_2_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_35_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 133117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_35 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 133117 = true := gap5_13_2_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_36_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 135517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_36 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 135517 = true := gap5_13_2_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_37_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 137917 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_37 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 137917 = true := gap5_13_2_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_38_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 140317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_38 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 140317 = true := gap5_13_2_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_39_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 142717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_39 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 142717 = true := gap5_13_2_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_40_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 145117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_40 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 145117 = true := gap5_13_2_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_41_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 147517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_41 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 147517 = true := gap5_13_2_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_42_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 149917 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_42 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 149917 = true := gap5_13_2_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_43_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 152317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_43 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 152317 = true := gap5_13_2_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_44_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 154717 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_44 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 154717 = true := gap5_13_2_wo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_45_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 157117 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_45 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 1200 157117 = true := gap5_13_2_wo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_46_pl : PLift (testOdd (walkStepPred 2 10 1 3983525325 7966951454) 559 159517 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_46 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 559 159517 = true := gap5_13_2_wo_46_pl.down

theorem gap5_13_2_wc_47 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 2400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_13 gap5_13_2_wo_14

theorem gap5_13_2_wc_48 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 3600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_47 gap5_13_2_wo_15

theorem gap5_13_2_wc_49 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 4800 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_48 gap5_13_2_wo_16

theorem gap5_13_2_wc_50 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 6000 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_49 gap5_13_2_wo_17

theorem gap5_13_2_wc_51 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 7200 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_50 gap5_13_2_wo_18

theorem gap5_13_2_wc_52 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 8400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_51 gap5_13_2_wo_19

theorem gap5_13_2_wc_53 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 9600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_52 gap5_13_2_wo_20

theorem gap5_13_2_wc_54 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 10800 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_53 gap5_13_2_wo_21

theorem gap5_13_2_wc_55 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 12000 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_54 gap5_13_2_wo_22

theorem gap5_13_2_wc_56 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 13200 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_55 gap5_13_2_wo_23

theorem gap5_13_2_wc_57 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 14400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_56 gap5_13_2_wo_24

theorem gap5_13_2_wc_58 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 15600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_57 gap5_13_2_wo_25

theorem gap5_13_2_wc_59 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 16800 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_58 gap5_13_2_wo_26

theorem gap5_13_2_wc_60 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 18000 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_59 gap5_13_2_wo_27

theorem gap5_13_2_wc_61 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 19200 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_60 gap5_13_2_wo_28

theorem gap5_13_2_wc_62 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 20400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_61 gap5_13_2_wo_29

theorem gap5_13_2_wc_63 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 21600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_62 gap5_13_2_wo_30

theorem gap5_13_2_wc_64 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 22800 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_63 gap5_13_2_wo_31

theorem gap5_13_2_wc_65 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 24000 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_64 gap5_13_2_wo_32

theorem gap5_13_2_wc_66 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 25200 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_65 gap5_13_2_wo_33

theorem gap5_13_2_wc_67 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 26400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_66 gap5_13_2_wo_34

theorem gap5_13_2_wc_68 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 27600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_67 gap5_13_2_wo_35

theorem gap5_13_2_wc_69 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 28800 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_68 gap5_13_2_wo_36

theorem gap5_13_2_wc_70 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 30000 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_69 gap5_13_2_wo_37

theorem gap5_13_2_wc_71 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 31200 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_70 gap5_13_2_wo_38

theorem gap5_13_2_wc_72 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 32400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_71 gap5_13_2_wo_39

theorem gap5_13_2_wc_73 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 33600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_72 gap5_13_2_wo_40

theorem gap5_13_2_wc_74 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 34800 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_73 gap5_13_2_wo_41

theorem gap5_13_2_wc_75 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 36000 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_74 gap5_13_2_wo_42

theorem gap5_13_2_wc_76 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 37200 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_75 gap5_13_2_wo_43

theorem gap5_13_2_wc_77 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 38400 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_76 gap5_13_2_wo_44

theorem gap5_13_2_wc_78 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 39600 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_77 gap5_13_2_wo_45

theorem gap5_13_2_wc_79 : testOdd (walkStepPred 2 10 1 3983525325 7966951454) 40159 80317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_78 gap5_13_2_wo_46

theorem gap5_13_2_wk_12 : walk 2 11 1 (389+2) 3983525325 7966951454 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_79

theorem gap5_13_2_wh1_11 : (Nat.ble ((10^21-1)/389+1) 3983525325 || walk 2 11 1 (389+2) 3983525325 7966951454) = true := or_right_true gap5_13_2_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_80_pl : PLift (powLoop 389 ((10^21-1)/389+1) (walk 2 11 1 (389+2)) 28 3983525325 7966951454 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_80 : powLoop 389 ((10^21-1)/389+1) (walk 2 11 1 (389+2)) 28 3983525325 7966951454 52514 = true := gap5_13_2_wh2_80_pl.down

theorem gap5_13_2_wh2_10 : powLoop 389 ((10^21-1)/389+1) (walk 2 11 1 (389+2)) 29 10240425 20480460 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_11 gap5_13_2_wh2_80

theorem gap5_13_2_wp389_8 : powLoop 389 ((10^21-1)/389+1) (walk 2 11 1 (389+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_9 gap5_13_2_wh2_10

theorem gap5_13_2_wo_7 : testOdd (walkStepPred 2 11 2 26325 52514) 1 389 = true := testOdd_one (or_right_true gap5_13_2_wp389_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_81_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 3 391 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_81 : testOdd (walkStepPred 2 11 2 26325 52514) 3 391 = true := gap5_13_2_wo_81_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_86_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 14143 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_86 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 14143 = true := gap5_13_2_wo_86_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_87_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 16543 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_87 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 16543 = true := gap5_13_2_wo_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_88_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 18943 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_88 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 18943 = true := gap5_13_2_wo_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_89_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 21343 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_89 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 21343 = true := gap5_13_2_wo_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_90_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 23743 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_90 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 23743 = true := gap5_13_2_wo_90_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_91_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 555 26143 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_91 : testOdd (walkStepPred 2 10 1 10451025 20900572) 555 26143 = true := gap5_13_2_wo_91_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_96_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 29395 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_96 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 29395 = true := gap5_13_2_wo_96_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_97_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 31795 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_97 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 31795 = true := gap5_13_2_wo_97_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_98_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 34195 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_98 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 34195 = true := gap5_13_2_wo_98_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_99_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 36595 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_99 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 36595 = true := gap5_13_2_wo_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_100_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 38995 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_100 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 38995 = true := gap5_13_2_wo_100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_101_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 41395 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_101 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 41395 = true := gap5_13_2_wo_101_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_102_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 43795 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_102 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 43795 = true := gap5_13_2_wo_102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_103_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 46195 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_103 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 46195 = true := gap5_13_2_wo_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_104_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 48595 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_104 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 48595 = true := gap5_13_2_wo_104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_105_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 50995 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_105 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 50995 = true := gap5_13_2_wo_105_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_106_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 53395 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_106 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 53395 = true := gap5_13_2_wo_106_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_107_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 55795 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_107 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 1200 55795 = true := gap5_13_2_wo_107_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_108_pl : PLift (testOdd (walkStepPred 2 9 0 284821784325 569624189288) 298 58195 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_108 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 298 58195 = true := gap5_13_2_wo_108_pl.down

theorem gap5_13_2_wc_109 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 2400 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_96 gap5_13_2_wo_97

theorem gap5_13_2_wc_110 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 3600 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_109 gap5_13_2_wo_98

theorem gap5_13_2_wc_111 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 4800 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_110 gap5_13_2_wo_99

theorem gap5_13_2_wc_112 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 6000 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_111 gap5_13_2_wo_100

theorem gap5_13_2_wc_113 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 7200 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_112 gap5_13_2_wo_101

theorem gap5_13_2_wc_114 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 8400 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_113 gap5_13_2_wo_102

theorem gap5_13_2_wc_115 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 9600 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_114 gap5_13_2_wo_103

theorem gap5_13_2_wc_116 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 10800 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_115 gap5_13_2_wo_104

theorem gap5_13_2_wc_117 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 12000 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_116 gap5_13_2_wo_105

theorem gap5_13_2_wc_118 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 13200 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_117 gap5_13_2_wo_106

theorem gap5_13_2_wc_119 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 14400 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_118 gap5_13_2_wo_107

theorem gap5_13_2_wc_120 : testOdd (walkStepPred 2 9 0 284821784325 569624189288) 14698 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_119 gap5_13_2_wo_108

theorem gap5_13_2_wk_95 : walk 2 10 0 (27253+2) 284821784325 569624189288 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_120

theorem gap5_13_2_wh1_94 : (Nat.ble ((10^21-1)/27253+1) 284821784325 || walk 2 10 0 (27253+2) 284821784325 569624189288) = true := or_right_true gap5_13_2_wk_95

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_121_pl : PLift (powLoop 27253 ((10^21-1)/27253+1) (walk 2 10 0 (27253+2)) 29 284821784325 569624189288 20900572 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_121 : powLoop 27253 ((10^21-1)/27253+1) (walk 2 10 0 (27253+2)) 29 284821784325 569624189288 20900572 = true := gap5_13_2_wh2_121_pl.down

theorem gap5_13_2_wp27253_93 : powLoop 27253 ((10^21-1)/27253+1) (walk 2 10 0 (27253+2)) 30 10451025 20900572 20900572 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_94 gap5_13_2_wh2_121

theorem gap5_13_2_wo_92 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1 27253 = true := testOdd_one (or_right_true gap5_13_2_wp27253_93)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_122_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 764 27255 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_122 : testOdd (walkStepPred 2 10 1 10451025 20900572) 764 27255 = true := gap5_13_2_wo_122_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_127_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 28785 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_127 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 28785 = true := gap5_13_2_wo_127_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_128_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 31185 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_128 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 31185 = true := gap5_13_2_wo_128_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_129_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 33585 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_129 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 33585 = true := gap5_13_2_wo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_130_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 35985 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_130 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 35985 = true := gap5_13_2_wo_130_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_131_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 38385 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_131 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 38385 = true := gap5_13_2_wo_131_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_132_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 40785 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_132 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 40785 = true := gap5_13_2_wo_132_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_133_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 43185 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_133 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 43185 = true := gap5_13_2_wo_133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_134_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 45585 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_134 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 45585 = true := gap5_13_2_wo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_135_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 47985 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_135 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 47985 = true := gap5_13_2_wo_135_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_136_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 50385 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_136 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 50385 = true := gap5_13_2_wo_136_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_137_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 52785 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_137 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 1200 52785 = true := gap5_13_2_wo_137_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_138_pl : PLift (testOdd (walkStepPred 2 9 0 300811852575 601602064448) 209 55185 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_138 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 209 55185 = true := gap5_13_2_wo_138_pl.down

theorem gap5_13_2_wc_139 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 2400 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_127 gap5_13_2_wo_128

theorem gap5_13_2_wc_140 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 3600 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_139 gap5_13_2_wo_129

theorem gap5_13_2_wc_141 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 4800 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_140 gap5_13_2_wo_130

theorem gap5_13_2_wc_142 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 6000 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_141 gap5_13_2_wo_131

theorem gap5_13_2_wc_143 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 7200 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_142 gap5_13_2_wo_132

theorem gap5_13_2_wc_144 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 8400 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_143 gap5_13_2_wo_133

theorem gap5_13_2_wc_145 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 9600 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_144 gap5_13_2_wo_134

theorem gap5_13_2_wc_146 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 10800 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_145 gap5_13_2_wo_135

theorem gap5_13_2_wc_147 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 12000 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_146 gap5_13_2_wo_136

theorem gap5_13_2_wc_148 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 13200 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_147 gap5_13_2_wo_137

theorem gap5_13_2_wc_149 : testOdd (walkStepPred 2 9 0 300811852575 601602064448) 13409 28785 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_148 gap5_13_2_wo_138

theorem gap5_13_2_wk_126 : walk 2 10 0 (28783+2) 300811852575 601602064448 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_149

theorem gap5_13_2_wh1_125 : (Nat.ble ((10^21-1)/28783+1) 300811852575 || walk 2 10 0 (28783+2) 300811852575 601602064448) = true := or_right_true gap5_13_2_wk_126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_150_pl : PLift (powLoop 28783 ((10^21-1)/28783+1) (walk 2 10 0 (28783+2)) 29 300811852575 601602064448 20900572 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_150 : powLoop 28783 ((10^21-1)/28783+1) (walk 2 10 0 (28783+2)) 29 300811852575 601602064448 20900572 = true := gap5_13_2_wh2_150_pl.down

theorem gap5_13_2_wp28783_124 : powLoop 28783 ((10^21-1)/28783+1) (walk 2 10 0 (28783+2)) 30 10451025 20900572 20900572 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_125 gap5_13_2_wh2_150

theorem gap5_13_2_wo_123 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1 28783 = true := testOdd_one (or_right_true gap5_13_2_wp28783_124)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_151_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 28785 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_151 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 28785 = true := gap5_13_2_wo_151_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_152_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 31185 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_152 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 31185 = true := gap5_13_2_wo_152_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_153_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 33585 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_153 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 33585 = true := gap5_13_2_wo_153_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_154_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 35985 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_154 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 35985 = true := gap5_13_2_wo_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_155_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 38385 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_155 : testOdd (walkStepPred 2 10 1 10451025 20900572) 1200 38385 = true := gap5_13_2_wo_155_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_156_pl : PLift (testOdd (walkStepPred 2 10 1 10451025 20900572) 822 40785 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_156 : testOdd (walkStepPred 2 10 1 10451025 20900572) 822 40785 = true := gap5_13_2_wo_156_pl.down

theorem gap5_13_2_wc_157 : testOdd (walkStepPred 2 10 1 10451025 20900572) 2400 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_86 gap5_13_2_wo_87

theorem gap5_13_2_wc_158 : testOdd (walkStepPred 2 10 1 10451025 20900572) 3600 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_157 gap5_13_2_wo_88

theorem gap5_13_2_wc_159 : testOdd (walkStepPred 2 10 1 10451025 20900572) 4800 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_158 gap5_13_2_wo_89

theorem gap5_13_2_wc_160 : testOdd (walkStepPred 2 10 1 10451025 20900572) 6000 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_159 gap5_13_2_wo_90

theorem gap5_13_2_wc_161 : testOdd (walkStepPred 2 10 1 10451025 20900572) 6555 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_160 gap5_13_2_wo_91

theorem gap5_13_2_wc_162 : testOdd (walkStepPred 2 10 1 10451025 20900572) 6556 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_161 gap5_13_2_wo_92

theorem gap5_13_2_wc_163 : testOdd (walkStepPred 2 10 1 10451025 20900572) 7320 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_162 gap5_13_2_wo_122

theorem gap5_13_2_wc_164 : testOdd (walkStepPred 2 10 1 10451025 20900572) 7321 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_163 gap5_13_2_wo_123

theorem gap5_13_2_wc_165 : testOdd (walkStepPred 2 10 1 10451025 20900572) 8521 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_164 gap5_13_2_wo_151

theorem gap5_13_2_wc_166 : testOdd (walkStepPred 2 10 1 10451025 20900572) 9721 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_165 gap5_13_2_wo_152

theorem gap5_13_2_wc_167 : testOdd (walkStepPred 2 10 1 10451025 20900572) 10921 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_166 gap5_13_2_wo_153

theorem gap5_13_2_wc_168 : testOdd (walkStepPred 2 10 1 10451025 20900572) 12121 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_167 gap5_13_2_wo_154

theorem gap5_13_2_wc_169 : testOdd (walkStepPred 2 10 1 10451025 20900572) 13321 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_168 gap5_13_2_wo_155

theorem gap5_13_2_wc_170 : testOdd (walkStepPred 2 10 1 10451025 20900572) 14143 14143 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_169 gap5_13_2_wo_156

theorem gap5_13_2_wk_85 : walk 2 11 1 (397+2) 10451025 20900572 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_170

theorem gap5_13_2_wh1_84 : (Nat.ble ((10^21-1)/397+1) 10451025 || walk 2 11 1 (397+2) 10451025 20900572) = true := or_right_true gap5_13_2_wk_85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_171_pl : PLift (powLoop 397 ((10^21-1)/397+1) (walk 2 11 1 (397+2)) 29 10451025 20900572 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_171 : powLoop 397 ((10^21-1)/397+1) (walk 2 11 1 (397+2)) 29 10451025 20900572 52514 = true := gap5_13_2_wh2_171_pl.down

theorem gap5_13_2_wp397_83 : powLoop 397 ((10^21-1)/397+1) (walk 2 11 1 (397+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_84 gap5_13_2_wh2_171

theorem gap5_13_2_wo_82 : testOdd (walkStepPred 2 11 2 26325 52514) 1 397 = true := testOdd_one (or_right_true gap5_13_2_wp397_83)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_172_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 399 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_172 : testOdd (walkStepPred 2 11 2 26325 52514) 11 399 = true := gap5_13_2_wo_172_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_177_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 216 4675 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_177 : testOdd (walkStepPred 2 10 1 11082825 22160908) 216 4675 = true := gap5_13_2_wo_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_182_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 55045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_182 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 55045 = true := gap5_13_2_wo_182_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_183_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 57445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_183 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 57445 = true := gap5_13_2_wo_183_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_184_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 59845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_184 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 59845 = true := gap5_13_2_wo_184_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_185_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 62245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_185 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 62245 = true := gap5_13_2_wo_185_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_186_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 64645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_186 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 64645 = true := gap5_13_2_wo_186_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_187_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 67045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_187 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 67045 = true := gap5_13_2_wo_187_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_188_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 69445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_188 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 69445 = true := gap5_13_2_wo_188_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_189_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 71845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_189 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 71845 = true := gap5_13_2_wo_189_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_190_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 74245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_190 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 74245 = true := gap5_13_2_wo_190_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_191_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 76645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_191 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 76645 = true := gap5_13_2_wo_191_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_192_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 79045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_192 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 79045 = true := gap5_13_2_wo_192_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_193_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 81445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_193 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 81445 = true := gap5_13_2_wo_193_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_194_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 83845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_194 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 83845 = true := gap5_13_2_wo_194_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_195_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 86245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_195 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 86245 = true := gap5_13_2_wo_195_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_196_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 88645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_196 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 88645 = true := gap5_13_2_wo_196_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_197_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 91045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_197 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 91045 = true := gap5_13_2_wo_197_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_198_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 93445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_198 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 93445 = true := gap5_13_2_wo_198_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_199_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 95845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_199 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 95845 = true := gap5_13_2_wo_199_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_200_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 98245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_200 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 98245 = true := gap5_13_2_wo_200_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_201_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 100645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_201 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 100645 = true := gap5_13_2_wo_201_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_202_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 103045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_202 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 103045 = true := gap5_13_2_wo_202_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_203_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 105445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_203 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1200 105445 = true := gap5_13_2_wo_203_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_204_pl : PLift (testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1124 107845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_204 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 1124 107845 = true := gap5_13_2_wo_204_pl.down

theorem gap5_13_2_wc_205 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 2400 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_182 gap5_13_2_wo_183

theorem gap5_13_2_wc_206 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 3600 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_205 gap5_13_2_wo_184

theorem gap5_13_2_wc_207 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 4800 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_206 gap5_13_2_wo_185

theorem gap5_13_2_wc_208 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 6000 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_207 gap5_13_2_wo_186

theorem gap5_13_2_wc_209 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 7200 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_208 gap5_13_2_wo_187

theorem gap5_13_2_wc_210 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 8400 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_209 gap5_13_2_wo_188

theorem gap5_13_2_wc_211 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 9600 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_210 gap5_13_2_wo_189

theorem gap5_13_2_wc_212 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 10800 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_211 gap5_13_2_wo_190

theorem gap5_13_2_wc_213 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 12000 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_212 gap5_13_2_wo_191

theorem gap5_13_2_wc_214 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 13200 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_213 gap5_13_2_wo_192

theorem gap5_13_2_wc_215 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 14400 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_214 gap5_13_2_wo_193

theorem gap5_13_2_wc_216 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 15600 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_215 gap5_13_2_wo_194

theorem gap5_13_2_wc_217 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 16800 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_216 gap5_13_2_wo_195

theorem gap5_13_2_wc_218 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 18000 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_217 gap5_13_2_wo_196

theorem gap5_13_2_wc_219 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 19200 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_218 gap5_13_2_wo_197

theorem gap5_13_2_wc_220 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 20400 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_219 gap5_13_2_wo_198

theorem gap5_13_2_wc_221 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 21600 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_220 gap5_13_2_wo_199

theorem gap5_13_2_wc_222 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 22800 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_221 gap5_13_2_wo_200

theorem gap5_13_2_wc_223 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 24000 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_222 gap5_13_2_wo_201

theorem gap5_13_2_wc_224 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 25200 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_223 gap5_13_2_wo_202

theorem gap5_13_2_wc_225 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 26400 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_224 gap5_13_2_wo_203

theorem gap5_13_2_wc_226 : testOdd (walkStepPred 2 9 0 56599987275 113197918064) 27524 55045 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_225 gap5_13_2_wo_204

theorem gap5_13_2_wk_181 : walk 2 10 0 (5107+2) 56599987275 113197918064 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_226

theorem gap5_13_2_wh1_180 : (Nat.ble ((10^21-1)/5107+1) 56599987275 || walk 2 10 0 (5107+2) 56599987275 113197918064) = true := or_right_true gap5_13_2_wk_181

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_227_pl : PLift (powLoop 5107 ((10^21-1)/5107+1) (walk 2 10 0 (5107+2)) 29 56599987275 113197918064 22160908 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_227 : powLoop 5107 ((10^21-1)/5107+1) (walk 2 10 0 (5107+2)) 29 56599987275 113197918064 22160908 = true := gap5_13_2_wh2_227_pl.down

theorem gap5_13_2_wp5107_179 : powLoop 5107 ((10^21-1)/5107+1) (walk 2 10 0 (5107+2)) 30 11082825 22160908 22160908 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_180 gap5_13_2_wh2_227

theorem gap5_13_2_wo_178 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1 5107 = true := testOdd_one (or_right_true gap5_13_2_wp5107_179)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_228_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 359 5109 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_228 : testOdd (walkStepPred 2 10 1 11082825 22160908) 359 5109 = true := gap5_13_2_wo_228_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_233_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 23609 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_233 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 23609 = true := gap5_13_2_wo_233_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_234_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 26009 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_234 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 26009 = true := gap5_13_2_wo_234_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_235_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 28409 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_235 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 28409 = true := gap5_13_2_wo_235_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_236_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 30809 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_236 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 30809 = true := gap5_13_2_wo_236_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_237_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 33209 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_237 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 33209 = true := gap5_13_2_wo_237_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_238_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 35609 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_238 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 35609 = true := gap5_13_2_wo_238_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_239_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 38009 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_239 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 38009 = true := gap5_13_2_wo_239_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_240_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 40409 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_240 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 40409 = true := gap5_13_2_wo_240_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_241_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 42809 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_241 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1200 42809 = true := gap5_13_2_wo_241_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_242_pl : PLift (testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1006 45209 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_242 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 1006 45209 = true := gap5_13_2_wo_242_pl.down

theorem gap5_13_2_wc_243 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 2400 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_233 gap5_13_2_wo_234

theorem gap5_13_2_wc_244 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 3600 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_243 gap5_13_2_wo_235

theorem gap5_13_2_wc_245 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 4800 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_244 gap5_13_2_wo_236

theorem gap5_13_2_wc_246 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 6000 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_245 gap5_13_2_wo_237

theorem gap5_13_2_wc_247 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 7200 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_246 gap5_13_2_wo_238

theorem gap5_13_2_wc_248 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 8400 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_247 gap5_13_2_wo_239

theorem gap5_13_2_wc_249 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 9600 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_248 gap5_13_2_wo_240

theorem gap5_13_2_wc_250 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 10800 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_249 gap5_13_2_wo_241

theorem gap5_13_2_wc_251 : testOdd (walkStepPred 2 9 0 64579621275 129153771824) 11806 23609 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_250 gap5_13_2_wo_242

theorem gap5_13_2_wk_232 : walk 2 10 0 (5827+2) 64579621275 129153771824 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_251

theorem gap5_13_2_wh1_231 : (Nat.ble ((10^21-1)/5827+1) 64579621275 || walk 2 10 0 (5827+2) 64579621275 129153771824) = true := or_right_true gap5_13_2_wk_232

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_252_pl : PLift (powLoop 5827 ((10^21-1)/5827+1) (walk 2 10 0 (5827+2)) 29 64579621275 129153771824 22160908 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_252 : powLoop 5827 ((10^21-1)/5827+1) (walk 2 10 0 (5827+2)) 29 64579621275 129153771824 22160908 = true := gap5_13_2_wh2_252_pl.down

theorem gap5_13_2_wp5827_230 : powLoop 5827 ((10^21-1)/5827+1) (walk 2 10 0 (5827+2)) 30 11082825 22160908 22160908 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_231 gap5_13_2_wh2_252

theorem gap5_13_2_wo_229 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1 5827 = true := testOdd_one (or_right_true gap5_13_2_wp5827_230)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_253_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 224 5829 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_253 : testOdd (walkStepPred 2 10 1 11082825 22160908) 224 5829 = true := gap5_13_2_wo_253_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_254_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 87 6277 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_254 : testOdd (walkStepPred 2 10 1 11082825 22160908) 87 6277 = true := gap5_13_2_wo_254_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_255_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 126 6451 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_255 : testOdd (walkStepPred 2 10 1 11082825 22160908) 126 6451 = true := gap5_13_2_wo_255_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_256_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 147 6703 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_256 : testOdd (walkStepPred 2 10 1 11082825 22160908) 147 6703 = true := gap5_13_2_wo_256_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_257_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 150 6997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_257 : testOdd (walkStepPred 2 10 1 11082825 22160908) 150 6997 = true := gap5_13_2_wo_257_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_258_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 228 7297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_258 : testOdd (walkStepPred 2 10 1 11082825 22160908) 228 7297 = true := gap5_13_2_wo_258_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_259_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 207 7753 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_259 : testOdd (walkStepPred 2 10 1 11082825 22160908) 207 7753 = true := gap5_13_2_wo_259_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_260_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 132 8167 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_260 : testOdd (walkStepPred 2 10 1 11082825 22160908) 132 8167 = true := gap5_13_2_wo_260_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_261_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 351 8431 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_261 : testOdd (walkStepPred 2 10 1 11082825 22160908) 351 8431 = true := gap5_13_2_wo_261_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_262_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 420 9133 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_262 : testOdd (walkStepPred 2 10 1 11082825 22160908) 420 9133 = true := gap5_13_2_wo_262_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_263_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 150 9973 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_263 : testOdd (walkStepPred 2 10 1 11082825 22160908) 150 9973 = true := gap5_13_2_wo_263_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_264_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 1187 10273 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_264 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1187 10273 = true := gap5_13_2_wo_264_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_265_pl : PLift (testOdd (walkStepPred 2 10 1 11082825 22160908) 689 12647 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_265 : testOdd (walkStepPred 2 10 1 11082825 22160908) 689 12647 = true := gap5_13_2_wo_265_pl.down

theorem gap5_13_2_wc_266 : testOdd (walkStepPred 2 10 1 11082825 22160908) 217 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_177 gap5_13_2_wo_178

theorem gap5_13_2_wc_267 : testOdd (walkStepPred 2 10 1 11082825 22160908) 576 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_266 gap5_13_2_wo_228

theorem gap5_13_2_wc_268 : testOdd (walkStepPred 2 10 1 11082825 22160908) 577 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_267 gap5_13_2_wo_229

theorem gap5_13_2_wc_269 : testOdd (walkStepPred 2 10 1 11082825 22160908) 801 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_268 gap5_13_2_wo_253

theorem gap5_13_2_wc_270 : testOdd (walkStepPred 2 10 1 11082825 22160908) 888 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_269 gap5_13_2_wo_254

theorem gap5_13_2_wc_271 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1014 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_270 gap5_13_2_wo_255

theorem gap5_13_2_wc_272 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1161 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_271 gap5_13_2_wo_256

theorem gap5_13_2_wc_273 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1311 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_272 gap5_13_2_wo_257

theorem gap5_13_2_wc_274 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1539 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_273 gap5_13_2_wo_258

theorem gap5_13_2_wc_275 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1746 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_274 gap5_13_2_wo_259

theorem gap5_13_2_wc_276 : testOdd (walkStepPred 2 10 1 11082825 22160908) 1878 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_275 gap5_13_2_wo_260

theorem gap5_13_2_wc_277 : testOdd (walkStepPred 2 10 1 11082825 22160908) 2229 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_276 gap5_13_2_wo_261

theorem gap5_13_2_wc_278 : testOdd (walkStepPred 2 10 1 11082825 22160908) 2649 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_277 gap5_13_2_wo_262

theorem gap5_13_2_wc_279 : testOdd (walkStepPred 2 10 1 11082825 22160908) 2799 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_278 gap5_13_2_wo_263

theorem gap5_13_2_wc_280 : testOdd (walkStepPred 2 10 1 11082825 22160908) 3986 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_279 gap5_13_2_wo_264

theorem gap5_13_2_wc_281 : testOdd (walkStepPred 2 10 1 11082825 22160908) 4675 4675 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_280 gap5_13_2_wo_265

theorem gap5_13_2_wk_176 : walk 2 11 1 (421+2) 11082825 22160908 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_281

theorem gap5_13_2_wh1_175 : (Nat.ble ((10^21-1)/421+1) 11082825 || walk 2 11 1 (421+2) 11082825 22160908) = true := or_right_true gap5_13_2_wk_176

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_282_pl : PLift (powLoop 421 ((10^21-1)/421+1) (walk 2 11 1 (421+2)) 29 11082825 22160908 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_282 : powLoop 421 ((10^21-1)/421+1) (walk 2 11 1 (421+2)) 29 11082825 22160908 52514 = true := gap5_13_2_wh2_282_pl.down

theorem gap5_13_2_wp421_174 : powLoop 421 ((10^21-1)/421+1) (walk 2 11 1 (421+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_175 gap5_13_2_wh2_282

theorem gap5_13_2_wo_173 : testOdd (walkStepPred 2 11 2 26325 52514) 1 421 = true := testOdd_one (or_right_true gap5_13_2_wp421_174)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_283_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 5 423 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_283 : testOdd (walkStepPred 2 11 2 26325 52514) 5 423 = true := gap5_13_2_wo_283_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_288_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 183 3577 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_288 : testOdd (walkStepPred 2 10 1 11398725 22791076) 183 3577 = true := gap5_13_2_wo_288_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_293_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 38389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_293 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 38389 = true := gap5_13_2_wo_293_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_294_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 40789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_294 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 40789 = true := gap5_13_2_wo_294_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_295_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 43189 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_295 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 43189 = true := gap5_13_2_wo_295_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_296_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 45589 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_296 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 45589 = true := gap5_13_2_wo_296_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_297_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 47989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_297 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 47989 = true := gap5_13_2_wo_297_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_298_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 50389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_298 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 50389 = true := gap5_13_2_wo_298_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_299_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 52789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_299 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 52789 = true := gap5_13_2_wo_299_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_300_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 55189 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_300 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 55189 = true := gap5_13_2_wo_300_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_301_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 57589 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_301 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 57589 = true := gap5_13_2_wo_301_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_302_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 59989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_302 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 59989 = true := gap5_13_2_wo_302_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_303_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 62389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_303 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 62389 = true := gap5_13_2_wo_303_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_304_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 64789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_304 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 64789 = true := gap5_13_2_wo_304_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_305_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 67189 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_305 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 67189 = true := gap5_13_2_wo_305_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_306_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 69589 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_306 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 69589 = true := gap5_13_2_wo_306_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_307_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 71989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_307 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1200 71989 = true := gap5_13_2_wo_307_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_308_pl : PLift (testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1195 74389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_308 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 1195 74389 = true := gap5_13_2_wo_308_pl.down

theorem gap5_13_2_wc_309 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 2400 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_293 gap5_13_2_wo_294

theorem gap5_13_2_wc_310 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 3600 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_309 gap5_13_2_wo_295

theorem gap5_13_2_wc_311 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 4800 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_310 gap5_13_2_wo_296

theorem gap5_13_2_wc_312 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 6000 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_311 gap5_13_2_wo_297

theorem gap5_13_2_wc_313 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 7200 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_312 gap5_13_2_wo_298

theorem gap5_13_2_wc_314 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 8400 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_313 gap5_13_2_wo_299

theorem gap5_13_2_wc_315 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 9600 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_314 gap5_13_2_wo_300

theorem gap5_13_2_wc_316 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 10800 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_315 gap5_13_2_wo_301

theorem gap5_13_2_wc_317 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 12000 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_316 gap5_13_2_wo_302

theorem gap5_13_2_wc_318 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 13200 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_317 gap5_13_2_wo_303

theorem gap5_13_2_wc_319 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 14400 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_318 gap5_13_2_wo_304

theorem gap5_13_2_wc_320 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 15600 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_319 gap5_13_2_wo_305

theorem gap5_13_2_wc_321 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 16800 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_320 gap5_13_2_wo_306

theorem gap5_13_2_wc_322 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 18000 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_321 gap5_13_2_wo_307

theorem gap5_13_2_wc_323 : testOdd (walkStepPred 2 9 0 44945172675 89888003744) 19195 38389 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_322 gap5_13_2_wo_308

theorem gap5_13_2_wk_292 : walk 2 10 0 (3943+2) 44945172675 89888003744 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_323

theorem gap5_13_2_wh1_291 : (Nat.ble ((10^21-1)/3943+1) 44945172675 || walk 2 10 0 (3943+2) 44945172675 89888003744) = true := or_right_true gap5_13_2_wk_292

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_324_pl : PLift (powLoop 3943 ((10^21-1)/3943+1) (walk 2 10 0 (3943+2)) 29 44945172675 89888003744 22791076 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_324 : powLoop 3943 ((10^21-1)/3943+1) (walk 2 10 0 (3943+2)) 29 44945172675 89888003744 22791076 = true := gap5_13_2_wh2_324_pl.down

theorem gap5_13_2_wp3943_290 : powLoop 3943 ((10^21-1)/3943+1) (walk 2 10 0 (3943+2)) 30 11398725 22791076 22791076 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_291 gap5_13_2_wh2_324

theorem gap5_13_2_wo_289 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1 3943 = true := testOdd_one (or_right_true gap5_13_2_wp3943_290)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_325_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 56 3945 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_325 : testOdd (walkStepPred 2 10 1 11398725 22791076) 56 3945 = true := gap5_13_2_wo_325_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_330_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 30145 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_330 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 30145 = true := gap5_13_2_wo_330_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_331_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 32545 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_331 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 32545 = true := gap5_13_2_wo_331_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_332_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 34945 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_332 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 34945 = true := gap5_13_2_wo_332_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_333_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 37345 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_333 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 37345 = true := gap5_13_2_wo_333_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_334_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 39745 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_334 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 39745 = true := gap5_13_2_wo_334_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_335_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 42145 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_335 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 42145 = true := gap5_13_2_wo_335_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_336_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 44545 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_336 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 44545 = true := gap5_13_2_wo_336_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_337_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 46945 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_337 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 46945 = true := gap5_13_2_wo_337_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_338_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 49345 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_338 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 49345 = true := gap5_13_2_wo_338_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_339_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 51745 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_339 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 51745 = true := gap5_13_2_wo_339_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_340_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 54145 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_340 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 54145 = true := gap5_13_2_wo_340_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_341_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 56545 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_341 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 1200 56545 = true := gap5_13_2_wo_341_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_342_pl : PLift (testOdd (walkStepPred 2 9 0 46244627325 92486186408) 673 58945 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_342 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 673 58945 = true := gap5_13_2_wo_342_pl.down

theorem gap5_13_2_wc_343 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 2400 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_330 gap5_13_2_wo_331

theorem gap5_13_2_wc_344 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 3600 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_343 gap5_13_2_wo_332

theorem gap5_13_2_wc_345 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 4800 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_344 gap5_13_2_wo_333

theorem gap5_13_2_wc_346 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 6000 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_345 gap5_13_2_wo_334

theorem gap5_13_2_wc_347 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 7200 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_346 gap5_13_2_wo_335

theorem gap5_13_2_wc_348 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 8400 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_347 gap5_13_2_wo_336

theorem gap5_13_2_wc_349 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 9600 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_348 gap5_13_2_wo_337

theorem gap5_13_2_wc_350 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 10800 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_349 gap5_13_2_wo_338

theorem gap5_13_2_wc_351 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 12000 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_350 gap5_13_2_wo_339

theorem gap5_13_2_wc_352 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 13200 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_351 gap5_13_2_wo_340

theorem gap5_13_2_wc_353 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 14400 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_352 gap5_13_2_wo_341

theorem gap5_13_2_wc_354 : testOdd (walkStepPred 2 9 0 46244627325 92486186408) 15073 30145 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_353 gap5_13_2_wo_342

theorem gap5_13_2_wk_329 : walk 2 10 0 (4057+2) 46244627325 92486186408 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_354

theorem gap5_13_2_wh1_328 : (Nat.ble ((10^21-1)/4057+1) 46244627325 || walk 2 10 0 (4057+2) 46244627325 92486186408) = true := or_right_true gap5_13_2_wk_329

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_355_pl : PLift (powLoop 4057 ((10^21-1)/4057+1) (walk 2 10 0 (4057+2)) 29 46244627325 92486186408 22791076 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_355 : powLoop 4057 ((10^21-1)/4057+1) (walk 2 10 0 (4057+2)) 29 46244627325 92486186408 22791076 = true := gap5_13_2_wh2_355_pl.down

theorem gap5_13_2_wp4057_327 : powLoop 4057 ((10^21-1)/4057+1) (walk 2 10 0 (4057+2)) 30 11398725 22791076 22791076 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_328 gap5_13_2_wh2_355

theorem gap5_13_2_wo_326 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1 4057 = true := testOdd_one (or_right_true gap5_13_2_wp4057_327)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_356_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 17 4059 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_356 : testOdd (walkStepPred 2 10 1 11398725 22791076) 17 4059 = true := gap5_13_2_wo_356_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_361_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 28295 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_361 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 28295 = true := gap5_13_2_wo_361_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_362_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 30695 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_362 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 30695 = true := gap5_13_2_wo_362_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_363_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 33095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_363 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 33095 = true := gap5_13_2_wo_363_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_364_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 35495 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_364 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 35495 = true := gap5_13_2_wo_364_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_365_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 37895 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_365 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 37895 = true := gap5_13_2_wo_365_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_366_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 40295 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_366 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 40295 = true := gap5_13_2_wo_366_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_367_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 42695 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_367 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 42695 = true := gap5_13_2_wo_367_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_368_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 45095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_368 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 45095 = true := gap5_13_2_wo_368_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_369_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 47495 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_369 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 47495 = true := gap5_13_2_wo_369_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_370_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 49895 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_370 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 49895 = true := gap5_13_2_wo_370_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_371_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 52295 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_371 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 1200 52295 = true := gap5_13_2_wo_371_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_372_pl : PLift (testOdd (walkStepPred 2 9 0 46654981425 93306665144) 949 54695 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_372 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 949 54695 = true := gap5_13_2_wo_372_pl.down

theorem gap5_13_2_wc_373 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 2400 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_361 gap5_13_2_wo_362

theorem gap5_13_2_wc_374 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 3600 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_373 gap5_13_2_wo_363

theorem gap5_13_2_wc_375 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 4800 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_374 gap5_13_2_wo_364

theorem gap5_13_2_wc_376 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 6000 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_375 gap5_13_2_wo_365

theorem gap5_13_2_wc_377 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 7200 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_376 gap5_13_2_wo_366

theorem gap5_13_2_wc_378 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 8400 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_377 gap5_13_2_wo_367

theorem gap5_13_2_wc_379 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 9600 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_378 gap5_13_2_wo_368

theorem gap5_13_2_wc_380 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 10800 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_379 gap5_13_2_wo_369

theorem gap5_13_2_wc_381 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 12000 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_380 gap5_13_2_wo_370

theorem gap5_13_2_wc_382 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 13200 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_381 gap5_13_2_wo_371

theorem gap5_13_2_wc_383 : testOdd (walkStepPred 2 9 0 46654981425 93306665144) 14149 28295 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_382 gap5_13_2_wo_372

theorem gap5_13_2_wk_360 : walk 2 10 0 (4093+2) 46654981425 93306665144 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_383

theorem gap5_13_2_wh1_359 : (Nat.ble ((10^21-1)/4093+1) 46654981425 || walk 2 10 0 (4093+2) 46654981425 93306665144) = true := or_right_true gap5_13_2_wk_360

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_384_pl : PLift (powLoop 4093 ((10^21-1)/4093+1) (walk 2 10 0 (4093+2)) 29 46654981425 93306665144 22791076 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_384 : powLoop 4093 ((10^21-1)/4093+1) (walk 2 10 0 (4093+2)) 29 46654981425 93306665144 22791076 = true := gap5_13_2_wh2_384_pl.down

theorem gap5_13_2_wp4093_358 : powLoop 4093 ((10^21-1)/4093+1) (walk 2 10 0 (4093+2)) 30 11398725 22791076 22791076 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_359 gap5_13_2_wh2_384

theorem gap5_13_2_wo_357 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1 4093 = true := testOdd_one (or_right_true gap5_13_2_wp4093_358)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_385_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 41 4095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_385 : testOdd (walkStepPred 2 10 1 11398725 22791076) 41 4095 = true := gap5_13_2_wo_385_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_390_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 24843 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_390 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 24843 = true := gap5_13_2_wo_390_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_391_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 27243 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_391 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 27243 = true := gap5_13_2_wo_391_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_392_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 29643 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_392 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 29643 = true := gap5_13_2_wo_392_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_393_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 32043 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_393 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 32043 = true := gap5_13_2_wo_393_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_394_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 34443 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_394 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 34443 = true := gap5_13_2_wo_394_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_395_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 36843 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_395 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 36843 = true := gap5_13_2_wo_395_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_396_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 39243 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_396 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 39243 = true := gap5_13_2_wo_396_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_397_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 41643 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_397 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 41643 = true := gap5_13_2_wo_397_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_398_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 44043 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_398 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 44043 = true := gap5_13_2_wo_398_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_399_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 46443 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_399 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 1200 46443 = true := gap5_13_2_wo_399_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_400_pl : PLift (testOdd (walkStepPred 2 9 0 47612474325 95221115528) 422 48843 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_400 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 422 48843 = true := gap5_13_2_wo_400_pl.down

theorem gap5_13_2_wc_401 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 2400 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_390 gap5_13_2_wo_391

theorem gap5_13_2_wc_402 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 3600 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_401 gap5_13_2_wo_392

theorem gap5_13_2_wc_403 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 4800 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_402 gap5_13_2_wo_393

theorem gap5_13_2_wc_404 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 6000 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_403 gap5_13_2_wo_394

theorem gap5_13_2_wc_405 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 7200 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_404 gap5_13_2_wo_395

theorem gap5_13_2_wc_406 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 8400 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_405 gap5_13_2_wo_396

theorem gap5_13_2_wc_407 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 9600 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_406 gap5_13_2_wo_397

theorem gap5_13_2_wc_408 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 10800 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_407 gap5_13_2_wo_398

theorem gap5_13_2_wc_409 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 12000 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_408 gap5_13_2_wo_399

theorem gap5_13_2_wc_410 : testOdd (walkStepPred 2 9 0 47612474325 95221115528) 12422 24843 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_409 gap5_13_2_wo_400

theorem gap5_13_2_wk_389 : walk 2 10 0 (4177+2) 47612474325 95221115528 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_410

theorem gap5_13_2_wh1_388 : (Nat.ble ((10^21-1)/4177+1) 47612474325 || walk 2 10 0 (4177+2) 47612474325 95221115528) = true := or_right_true gap5_13_2_wk_389

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_411_pl : PLift (powLoop 4177 ((10^21-1)/4177+1) (walk 2 10 0 (4177+2)) 29 47612474325 95221115528 22791076 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_411 : powLoop 4177 ((10^21-1)/4177+1) (walk 2 10 0 (4177+2)) 29 47612474325 95221115528 22791076 = true := gap5_13_2_wh2_411_pl.down

theorem gap5_13_2_wp4177_387 : powLoop 4177 ((10^21-1)/4177+1) (walk 2 10 0 (4177+2)) 30 11398725 22791076 22791076 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_388 gap5_13_2_wh2_411

theorem gap5_13_2_wo_386 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1 4177 = true := testOdd_one (or_right_true gap5_13_2_wp4177_387)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_412_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 32 4179 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_412 : testOdd (walkStepPred 2 10 1 11398725 22791076) 32 4179 = true := gap5_13_2_wo_412_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_417_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 22739 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_417 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 22739 = true := gap5_13_2_wo_417_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_418_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 25139 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_418 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 25139 = true := gap5_13_2_wo_418_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_419_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 27539 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_419 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 27539 = true := gap5_13_2_wo_419_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_420_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 29939 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_420 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 29939 = true := gap5_13_2_wo_420_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_421_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 32339 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_421 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 32339 = true := gap5_13_2_wo_421_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_422_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 34739 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_422 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 34739 = true := gap5_13_2_wo_422_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_423_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 37139 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_423 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 37139 = true := gap5_13_2_wo_423_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_424_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 39539 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_424 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 39539 = true := gap5_13_2_wo_424_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_425_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 41939 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_425 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 1200 41939 = true := gap5_13_2_wo_425_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_426_pl : PLift (testOdd (walkStepPred 2 9 0 48364790175 96725326544) 571 44339 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_426 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 571 44339 = true := gap5_13_2_wo_426_pl.down

theorem gap5_13_2_wc_427 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 2400 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_417 gap5_13_2_wo_418

theorem gap5_13_2_wc_428 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 3600 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_427 gap5_13_2_wo_419

theorem gap5_13_2_wc_429 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 4800 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_428 gap5_13_2_wo_420

theorem gap5_13_2_wc_430 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 6000 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_429 gap5_13_2_wo_421

theorem gap5_13_2_wc_431 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 7200 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_430 gap5_13_2_wo_422

theorem gap5_13_2_wc_432 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 8400 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_431 gap5_13_2_wo_423

theorem gap5_13_2_wc_433 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 9600 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_432 gap5_13_2_wo_424

theorem gap5_13_2_wc_434 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 10800 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_433 gap5_13_2_wo_425

theorem gap5_13_2_wc_435 : testOdd (walkStepPred 2 9 0 48364790175 96725326544) 11371 22739 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_434 gap5_13_2_wo_426

theorem gap5_13_2_wk_416 : walk 2 10 0 (4243+2) 48364790175 96725326544 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_435

theorem gap5_13_2_wh1_415 : (Nat.ble ((10^21-1)/4243+1) 48364790175 || walk 2 10 0 (4243+2) 48364790175 96725326544) = true := or_right_true gap5_13_2_wk_416

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_436_pl : PLift (powLoop 4243 ((10^21-1)/4243+1) (walk 2 10 0 (4243+2)) 29 48364790175 96725326544 22791076 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_436 : powLoop 4243 ((10^21-1)/4243+1) (walk 2 10 0 (4243+2)) 29 48364790175 96725326544 22791076 = true := gap5_13_2_wh2_436_pl.down

theorem gap5_13_2_wp4243_414 : powLoop 4243 ((10^21-1)/4243+1) (walk 2 10 0 (4243+2)) 30 11398725 22791076 22791076 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_415 gap5_13_2_wh2_436

theorem gap5_13_2_wo_413 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1 4243 = true := testOdd_one (or_right_true gap5_13_2_wp4243_414)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_437_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 158 4245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_437 : testOdd (walkStepPred 2 10 1 11398725 22791076) 158 4245 = true := gap5_13_2_wo_437_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_438_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 231 4561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_438 : testOdd (walkStepPred 2 10 1 11398725 22791076) 231 4561 = true := gap5_13_2_wo_438_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_439_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 72 5023 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_439 : testOdd (walkStepPred 2 10 1 11398725 22791076) 72 5023 = true := gap5_13_2_wo_439_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_440_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 228 5167 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_440 : testOdd (walkStepPred 2 10 1 11398725 22791076) 228 5167 = true := gap5_13_2_wo_440_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_441_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 30 5623 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_441 : testOdd (walkStepPred 2 10 1 11398725 22791076) 30 5623 = true := gap5_13_2_wo_441_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_442_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 180 5683 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_442 : testOdd (walkStepPred 2 10 1 11398725 22791076) 180 5683 = true := gap5_13_2_wo_442_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_443_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 597 6043 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_443 : testOdd (walkStepPred 2 10 1 11398725 22791076) 597 6043 = true := gap5_13_2_wo_443_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_444_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 525 7237 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_444 : testOdd (walkStepPred 2 10 1 11398725 22791076) 525 7237 = true := gap5_13_2_wo_444_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_445_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 600 8287 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_445 : testOdd (walkStepPred 2 10 1 11398725 22791076) 600 8287 = true := gap5_13_2_wo_445_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_446_pl : PLift (testOdd (walkStepPred 2 10 1 11398725 22791076) 622 9487 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_446 : testOdd (walkStepPred 2 10 1 11398725 22791076) 622 9487 = true := gap5_13_2_wo_446_pl.down

theorem gap5_13_2_wc_447 : testOdd (walkStepPred 2 10 1 11398725 22791076) 184 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_288 gap5_13_2_wo_289

theorem gap5_13_2_wc_448 : testOdd (walkStepPred 2 10 1 11398725 22791076) 240 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_447 gap5_13_2_wo_325

theorem gap5_13_2_wc_449 : testOdd (walkStepPred 2 10 1 11398725 22791076) 241 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_448 gap5_13_2_wo_326

theorem gap5_13_2_wc_450 : testOdd (walkStepPred 2 10 1 11398725 22791076) 258 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_449 gap5_13_2_wo_356

theorem gap5_13_2_wc_451 : testOdd (walkStepPred 2 10 1 11398725 22791076) 259 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_450 gap5_13_2_wo_357

theorem gap5_13_2_wc_452 : testOdd (walkStepPred 2 10 1 11398725 22791076) 300 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_451 gap5_13_2_wo_385

theorem gap5_13_2_wc_453 : testOdd (walkStepPred 2 10 1 11398725 22791076) 301 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_452 gap5_13_2_wo_386

theorem gap5_13_2_wc_454 : testOdd (walkStepPred 2 10 1 11398725 22791076) 333 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_453 gap5_13_2_wo_412

theorem gap5_13_2_wc_455 : testOdd (walkStepPred 2 10 1 11398725 22791076) 334 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_454 gap5_13_2_wo_413

theorem gap5_13_2_wc_456 : testOdd (walkStepPred 2 10 1 11398725 22791076) 492 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_455 gap5_13_2_wo_437

theorem gap5_13_2_wc_457 : testOdd (walkStepPred 2 10 1 11398725 22791076) 723 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_456 gap5_13_2_wo_438

theorem gap5_13_2_wc_458 : testOdd (walkStepPred 2 10 1 11398725 22791076) 795 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_457 gap5_13_2_wo_439

theorem gap5_13_2_wc_459 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1023 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_458 gap5_13_2_wo_440

theorem gap5_13_2_wc_460 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1053 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_459 gap5_13_2_wo_441

theorem gap5_13_2_wc_461 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1233 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_460 gap5_13_2_wo_442

theorem gap5_13_2_wc_462 : testOdd (walkStepPred 2 10 1 11398725 22791076) 1830 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_461 gap5_13_2_wo_443

theorem gap5_13_2_wc_463 : testOdd (walkStepPred 2 10 1 11398725 22791076) 2355 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_462 gap5_13_2_wo_444

theorem gap5_13_2_wc_464 : testOdd (walkStepPred 2 10 1 11398725 22791076) 2955 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_463 gap5_13_2_wo_445

theorem gap5_13_2_wc_465 : testOdd (walkStepPred 2 10 1 11398725 22791076) 3577 3577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_464 gap5_13_2_wo_446

theorem gap5_13_2_wk_287 : walk 2 11 1 (433+2) 11398725 22791076 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_465

theorem gap5_13_2_wh1_286 : (Nat.ble ((10^21-1)/433+1) 11398725 || walk 2 11 1 (433+2) 11398725 22791076) = true := or_right_true gap5_13_2_wk_287

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_466_pl : PLift (powLoop 433 ((10^21-1)/433+1) (walk 2 11 1 (433+2)) 29 11398725 22791076 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_466 : powLoop 433 ((10^21-1)/433+1) (walk 2 11 1 (433+2)) 29 11398725 22791076 52514 = true := gap5_13_2_wh2_466_pl.down

theorem gap5_13_2_wp433_285 : powLoop 433 ((10^21-1)/433+1) (walk 2 11 1 (433+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_286 gap5_13_2_wh2_466

theorem gap5_13_2_wo_284 : testOdd (walkStepPred 2 11 2 26325 52514) 1 433 = true := testOdd_one (or_right_true gap5_13_2_wp433_285)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_467_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_467 : testOdd (walkStepPred 2 11 2 26325 52514) 11 435 = true := gap5_13_2_wo_467_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_472_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 30 2497 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_472 : testOdd (walkStepPred 2 10 1 12030525 24051412) 30 2497 = true := gap5_13_2_wo_472_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_477_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 103759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_477 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 103759 = true := gap5_13_2_wo_477_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_478_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 106159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_478 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 106159 = true := gap5_13_2_wo_478_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_479_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 108559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_479 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 108559 = true := gap5_13_2_wo_479_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_480_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 110959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_480 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 110959 = true := gap5_13_2_wo_480_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_481_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 113359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_481 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 113359 = true := gap5_13_2_wo_481_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_482_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 115759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_482 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 115759 = true := gap5_13_2_wo_482_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_483_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 118159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_483 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 118159 = true := gap5_13_2_wo_483_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_484_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 120559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_484 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 120559 = true := gap5_13_2_wo_484_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_485_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 122959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_485 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 122959 = true := gap5_13_2_wo_485_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_486_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 125359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_486 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 125359 = true := gap5_13_2_wo_486_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_487_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 127759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_487 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 127759 = true := gap5_13_2_wo_487_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_488_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 130159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_488 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 130159 = true := gap5_13_2_wo_488_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_489_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 132559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_489 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 132559 = true := gap5_13_2_wo_489_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_490_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 134959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_490 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 134959 = true := gap5_13_2_wo_490_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_491_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 137359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_491 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 137359 = true := gap5_13_2_wo_491_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_492_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 139759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_492 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 139759 = true := gap5_13_2_wo_492_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_493_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 142159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_493 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 142159 = true := gap5_13_2_wo_493_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_494_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 144559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_494 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 144559 = true := gap5_13_2_wo_494_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_495_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 146959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_495 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 146959 = true := gap5_13_2_wo_495_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_496_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 149359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_496 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 149359 = true := gap5_13_2_wo_496_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_497_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 151759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_497 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 151759 = true := gap5_13_2_wo_497_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_498_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 154159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_498 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 154159 = true := gap5_13_2_wo_498_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_499_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 156559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_499 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 156559 = true := gap5_13_2_wo_499_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_500_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 158959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_500 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 158959 = true := gap5_13_2_wo_500_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_501_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 161359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_501 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 161359 = true := gap5_13_2_wo_501_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_502_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 163759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_502 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 163759 = true := gap5_13_2_wo_502_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_503_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 166159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_503 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 166159 = true := gap5_13_2_wo_503_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_504_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 168559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_504 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 168559 = true := gap5_13_2_wo_504_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_505_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 170959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_505 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 170959 = true := gap5_13_2_wo_505_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_506_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 173359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_506 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 173359 = true := gap5_13_2_wo_506_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_507_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 175759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_507 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 175759 = true := gap5_13_2_wo_507_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_508_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 178159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_508 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 178159 = true := gap5_13_2_wo_508_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_509_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 180559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_509 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 180559 = true := gap5_13_2_wo_509_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_510_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 182959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_510 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 182959 = true := gap5_13_2_wo_510_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_511_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 185359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_511 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 185359 = true := gap5_13_2_wo_511_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_512_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 187759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_512 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 187759 = true := gap5_13_2_wo_512_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_513_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 190159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_513 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 190159 = true := gap5_13_2_wo_513_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_514_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 192559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_514 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 192559 = true := gap5_13_2_wo_514_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_515_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 194959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_515 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 194959 = true := gap5_13_2_wo_515_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_516_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 197359 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_516 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 197359 = true := gap5_13_2_wo_516_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_517_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 199759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_517 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 199759 = true := gap5_13_2_wo_517_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_518_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 202159 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_518 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 202159 = true := gap5_13_2_wo_518_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_519_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 204559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_519 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 1200 204559 = true := gap5_13_2_wo_519_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_520_pl : PLift (testOdd (walkStepPred 2 9 0 30762052425 61523511896) 280 206959 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_520 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 280 206959 = true := gap5_13_2_wo_520_pl.down

theorem gap5_13_2_wc_521 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 2400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_477 gap5_13_2_wo_478

theorem gap5_13_2_wc_522 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 3600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_521 gap5_13_2_wo_479

theorem gap5_13_2_wc_523 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 4800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_522 gap5_13_2_wo_480

theorem gap5_13_2_wc_524 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 6000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_523 gap5_13_2_wo_481

theorem gap5_13_2_wc_525 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 7200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_524 gap5_13_2_wo_482

theorem gap5_13_2_wc_526 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 8400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_525 gap5_13_2_wo_483

theorem gap5_13_2_wc_527 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 9600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_526 gap5_13_2_wo_484

theorem gap5_13_2_wc_528 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 10800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_527 gap5_13_2_wo_485

theorem gap5_13_2_wc_529 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 12000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_528 gap5_13_2_wo_486

theorem gap5_13_2_wc_530 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 13200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_529 gap5_13_2_wo_487

theorem gap5_13_2_wc_531 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 14400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_530 gap5_13_2_wo_488

theorem gap5_13_2_wc_532 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 15600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_531 gap5_13_2_wo_489

theorem gap5_13_2_wc_533 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 16800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_532 gap5_13_2_wo_490

theorem gap5_13_2_wc_534 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 18000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_533 gap5_13_2_wo_491

theorem gap5_13_2_wc_535 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 19200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_534 gap5_13_2_wo_492

theorem gap5_13_2_wc_536 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 20400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_535 gap5_13_2_wo_493

theorem gap5_13_2_wc_537 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 21600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_536 gap5_13_2_wo_494

theorem gap5_13_2_wc_538 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 22800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_537 gap5_13_2_wo_495

theorem gap5_13_2_wc_539 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 24000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_538 gap5_13_2_wo_496

theorem gap5_13_2_wc_540 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 25200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_539 gap5_13_2_wo_497

theorem gap5_13_2_wc_541 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 26400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_540 gap5_13_2_wo_498

theorem gap5_13_2_wc_542 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 27600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_541 gap5_13_2_wo_499

theorem gap5_13_2_wc_543 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 28800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_542 gap5_13_2_wo_500

theorem gap5_13_2_wc_544 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 30000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_543 gap5_13_2_wo_501

theorem gap5_13_2_wc_545 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 31200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_544 gap5_13_2_wo_502

theorem gap5_13_2_wc_546 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 32400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_545 gap5_13_2_wo_503

theorem gap5_13_2_wc_547 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 33600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_546 gap5_13_2_wo_504

theorem gap5_13_2_wc_548 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 34800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_547 gap5_13_2_wo_505

theorem gap5_13_2_wc_549 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 36000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_548 gap5_13_2_wo_506

theorem gap5_13_2_wc_550 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 37200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_549 gap5_13_2_wo_507

theorem gap5_13_2_wc_551 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 38400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_550 gap5_13_2_wo_508

theorem gap5_13_2_wc_552 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 39600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_551 gap5_13_2_wo_509

theorem gap5_13_2_wc_553 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 40800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_552 gap5_13_2_wo_510

theorem gap5_13_2_wc_554 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 42000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_553 gap5_13_2_wo_511

theorem gap5_13_2_wc_555 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 43200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_554 gap5_13_2_wo_512

theorem gap5_13_2_wc_556 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 44400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_555 gap5_13_2_wo_513

theorem gap5_13_2_wc_557 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 45600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_556 gap5_13_2_wo_514

theorem gap5_13_2_wc_558 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 46800 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_557 gap5_13_2_wo_515

theorem gap5_13_2_wc_559 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 48000 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_558 gap5_13_2_wo_516

theorem gap5_13_2_wc_560 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 49200 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_559 gap5_13_2_wo_517

theorem gap5_13_2_wc_561 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 50400 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_560 gap5_13_2_wo_518

theorem gap5_13_2_wc_562 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 51600 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_561 gap5_13_2_wo_519

theorem gap5_13_2_wc_563 : testOdd (walkStepPred 2 9 0 30762052425 61523511896) 51880 103759 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_562 gap5_13_2_wo_520

theorem gap5_13_2_wk_476 : walk 2 10 0 (2557+2) 30762052425 61523511896 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_563

theorem gap5_13_2_wh1_475 : (Nat.ble ((10^21-1)/2557+1) 30762052425 || walk 2 10 0 (2557+2) 30762052425 61523511896) = true := or_right_true gap5_13_2_wk_476

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_564_pl : PLift (powLoop 2557 ((10^21-1)/2557+1) (walk 2 10 0 (2557+2)) 29 30762052425 61523511896 24051412 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_564 : powLoop 2557 ((10^21-1)/2557+1) (walk 2 10 0 (2557+2)) 29 30762052425 61523511896 24051412 = true := gap5_13_2_wh2_564_pl.down

theorem gap5_13_2_wp2557_474 : powLoop 2557 ((10^21-1)/2557+1) (walk 2 10 0 (2557+2)) 30 12030525 24051412 24051412 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_475 gap5_13_2_wh2_564

theorem gap5_13_2_wo_473 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1 2557 = true := testOdd_one (or_right_true gap5_13_2_wp2557_474)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_565_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 44 2559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_565 : testOdd (walkStepPred 2 10 1 12030525 24051412) 44 2559 = true := gap5_13_2_wo_565_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_570_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 43611 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_570 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 43611 = true := gap5_13_2_wo_570_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_571_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 46011 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_571 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 46011 = true := gap5_13_2_wo_571_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_572_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 48411 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_572 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 48411 = true := gap5_13_2_wo_572_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_573_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 50811 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_573 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 50811 = true := gap5_13_2_wo_573_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_574_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 53211 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_574 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 53211 = true := gap5_13_2_wo_574_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_575_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 55611 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_575 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 55611 = true := gap5_13_2_wo_575_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_576_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 58011 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_576 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 58011 = true := gap5_13_2_wo_576_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_577_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 60411 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_577 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 60411 = true := gap5_13_2_wo_577_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_578_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 62811 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_578 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 62811 = true := gap5_13_2_wo_578_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_579_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 65211 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_579 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 65211 = true := gap5_13_2_wo_579_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_580_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 67611 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_580 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 67611 = true := gap5_13_2_wo_580_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_581_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 70011 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_581 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 70011 = true := gap5_13_2_wo_581_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_582_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 72411 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_582 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 72411 = true := gap5_13_2_wo_582_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_583_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 74811 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_583 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 74811 = true := gap5_13_2_wo_583_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_584_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 77211 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_584 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 77211 = true := gap5_13_2_wo_584_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_585_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 79611 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_585 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 79611 = true := gap5_13_2_wo_585_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_586_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 82011 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_586 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 82011 = true := gap5_13_2_wo_586_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_587_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 84411 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_587 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 1200 84411 = true := gap5_13_2_wo_587_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_588_pl : PLift (testOdd (walkStepPred 2 9 0 31844799675 63688138976) 207 86811 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_588 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 207 86811 = true := gap5_13_2_wo_588_pl.down

theorem gap5_13_2_wc_589 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 2400 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_570 gap5_13_2_wo_571

theorem gap5_13_2_wc_590 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 3600 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_589 gap5_13_2_wo_572

theorem gap5_13_2_wc_591 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 4800 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_590 gap5_13_2_wo_573

theorem gap5_13_2_wc_592 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 6000 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_591 gap5_13_2_wo_574

theorem gap5_13_2_wc_593 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 7200 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_592 gap5_13_2_wo_575

theorem gap5_13_2_wc_594 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 8400 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_593 gap5_13_2_wo_576

theorem gap5_13_2_wc_595 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 9600 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_594 gap5_13_2_wo_577

theorem gap5_13_2_wc_596 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 10800 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_595 gap5_13_2_wo_578

theorem gap5_13_2_wc_597 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 12000 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_596 gap5_13_2_wo_579

theorem gap5_13_2_wc_598 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 13200 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_597 gap5_13_2_wo_580

theorem gap5_13_2_wc_599 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 14400 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_598 gap5_13_2_wo_581

theorem gap5_13_2_wc_600 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 15600 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_599 gap5_13_2_wo_582

theorem gap5_13_2_wc_601 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 16800 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_600 gap5_13_2_wo_583

theorem gap5_13_2_wc_602 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 18000 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_601 gap5_13_2_wo_584

theorem gap5_13_2_wc_603 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 19200 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_602 gap5_13_2_wo_585

theorem gap5_13_2_wc_604 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 20400 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_603 gap5_13_2_wo_586

theorem gap5_13_2_wc_605 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 21600 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_604 gap5_13_2_wo_587

theorem gap5_13_2_wc_606 : testOdd (walkStepPred 2 9 0 31844799675 63688138976) 21807 43611 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_605 gap5_13_2_wo_588

theorem gap5_13_2_wk_569 : walk 2 10 0 (2647+2) 31844799675 63688138976 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_606

theorem gap5_13_2_wh1_568 : (Nat.ble ((10^21-1)/2647+1) 31844799675 || walk 2 10 0 (2647+2) 31844799675 63688138976) = true := or_right_true gap5_13_2_wk_569

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_607_pl : PLift (powLoop 2647 ((10^21-1)/2647+1) (walk 2 10 0 (2647+2)) 29 31844799675 63688138976 24051412 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_607 : powLoop 2647 ((10^21-1)/2647+1) (walk 2 10 0 (2647+2)) 29 31844799675 63688138976 24051412 = true := gap5_13_2_wh2_607_pl.down

theorem gap5_13_2_wp2647_567 : powLoop 2647 ((10^21-1)/2647+1) (walk 2 10 0 (2647+2)) 30 12030525 24051412 24051412 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_568 gap5_13_2_wh2_607

theorem gap5_13_2_wo_566 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1 2647 = true := testOdd_one (or_right_true gap5_13_2_wp2647_567)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_608_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 11 2649 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_608 : testOdd (walkStepPred 2 10 1 12030525 24051412) 11 2649 = true := gap5_13_2_wo_608_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_613_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 37989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_613 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 37989 = true := gap5_13_2_wo_613_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_614_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 40389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_614 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 40389 = true := gap5_13_2_wo_614_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_615_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 42789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_615 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 42789 = true := gap5_13_2_wo_615_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_616_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 45189 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_616 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 45189 = true := gap5_13_2_wo_616_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_617_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 47589 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_617 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 47589 = true := gap5_13_2_wo_617_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_618_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 49989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_618 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 49989 = true := gap5_13_2_wo_618_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_619_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 52389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_619 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 52389 = true := gap5_13_2_wo_619_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_620_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 54789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_620 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 54789 = true := gap5_13_2_wo_620_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_621_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 57189 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_621 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 57189 = true := gap5_13_2_wo_621_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_622_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 59589 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_622 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 59589 = true := gap5_13_2_wo_622_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_623_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 61989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_623 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 61989 = true := gap5_13_2_wo_623_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_624_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 64389 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_624 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 64389 = true := gap5_13_2_wo_624_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_625_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 66789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_625 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 66789 = true := gap5_13_2_wo_625_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_626_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 69189 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_626 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 69189 = true := gap5_13_2_wo_626_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_627_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 71589 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_627 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 1200 71589 = true := gap5_13_2_wo_627_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_628_pl : PLift (testOdd (walkStepPred 2 9 0 32133532275 64265372864) 996 73989 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_628 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 996 73989 = true := gap5_13_2_wo_628_pl.down

theorem gap5_13_2_wc_629 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 2400 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_613 gap5_13_2_wo_614

theorem gap5_13_2_wc_630 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 3600 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_629 gap5_13_2_wo_615

theorem gap5_13_2_wc_631 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 4800 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_630 gap5_13_2_wo_616

theorem gap5_13_2_wc_632 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 6000 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_631 gap5_13_2_wo_617

theorem gap5_13_2_wc_633 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 7200 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_632 gap5_13_2_wo_618

theorem gap5_13_2_wc_634 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 8400 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_633 gap5_13_2_wo_619

theorem gap5_13_2_wc_635 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 9600 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_634 gap5_13_2_wo_620

theorem gap5_13_2_wc_636 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 10800 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_635 gap5_13_2_wo_621

theorem gap5_13_2_wc_637 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 12000 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_636 gap5_13_2_wo_622

theorem gap5_13_2_wc_638 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 13200 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_637 gap5_13_2_wo_623

theorem gap5_13_2_wc_639 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 14400 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_638 gap5_13_2_wo_624

theorem gap5_13_2_wc_640 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 15600 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_639 gap5_13_2_wo_625

theorem gap5_13_2_wc_641 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 16800 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_640 gap5_13_2_wo_626

theorem gap5_13_2_wc_642 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 18000 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_641 gap5_13_2_wo_627

theorem gap5_13_2_wc_643 : testOdd (walkStepPred 2 9 0 32133532275 64265372864) 18996 37989 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_642 gap5_13_2_wo_628

theorem gap5_13_2_wk_612 : walk 2 10 0 (2671+2) 32133532275 64265372864 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_643

theorem gap5_13_2_wh1_611 : (Nat.ble ((10^21-1)/2671+1) 32133532275 || walk 2 10 0 (2671+2) 32133532275 64265372864) = true := or_right_true gap5_13_2_wk_612

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_644_pl : PLift (powLoop 2671 ((10^21-1)/2671+1) (walk 2 10 0 (2671+2)) 29 32133532275 64265372864 24051412 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_644 : powLoop 2671 ((10^21-1)/2671+1) (walk 2 10 0 (2671+2)) 29 32133532275 64265372864 24051412 = true := gap5_13_2_wh2_644_pl.down

theorem gap5_13_2_wp2671_610 : powLoop 2671 ((10^21-1)/2671+1) (walk 2 10 0 (2671+2)) 30 12030525 24051412 24051412 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_611 gap5_13_2_wh2_644

theorem gap5_13_2_wo_609 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1 2671 = true := testOdd_one (or_right_true gap5_13_2_wp2671_610)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_645_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 5 2673 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_645 : testOdd (walkStepPred 2 10 1 12030525 24051412) 5 2673 = true := gap5_13_2_wo_645_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_650_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 35719 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_650 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 35719 = true := gap5_13_2_wo_650_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_651_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 38119 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_651 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 38119 = true := gap5_13_2_wo_651_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_652_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 40519 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_652 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 40519 = true := gap5_13_2_wo_652_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_653_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 42919 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_653 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 42919 = true := gap5_13_2_wo_653_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_654_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 45319 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_654 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 45319 = true := gap5_13_2_wo_654_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_655_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 47719 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_655 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 47719 = true := gap5_13_2_wo_655_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_656_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 50119 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_656 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 50119 = true := gap5_13_2_wo_656_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_657_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 52519 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_657 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 52519 = true := gap5_13_2_wo_657_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_658_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 54919 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_658 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 54919 = true := gap5_13_2_wo_658_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_659_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 57319 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_659 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 57319 = true := gap5_13_2_wo_659_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_660_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 59719 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_660 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 59719 = true := gap5_13_2_wo_660_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_661_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 62119 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_661 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 62119 = true := gap5_13_2_wo_661_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_662_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 64519 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_662 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 64519 = true := gap5_13_2_wo_662_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_663_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 66919 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_663 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1200 66919 = true := gap5_13_2_wo_663_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_664_pl : PLift (testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1060 69319 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_664 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 1060 69319 = true := gap5_13_2_wo_664_pl.down

theorem gap5_13_2_wc_665 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 2400 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_650 gap5_13_2_wo_651

theorem gap5_13_2_wc_666 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 3600 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_665 gap5_13_2_wo_652

theorem gap5_13_2_wc_667 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 4800 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_666 gap5_13_2_wo_653

theorem gap5_13_2_wc_668 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 6000 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_667 gap5_13_2_wo_654

theorem gap5_13_2_wc_669 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 7200 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_668 gap5_13_2_wo_655

theorem gap5_13_2_wc_670 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 8400 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_669 gap5_13_2_wo_656

theorem gap5_13_2_wc_671 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 9600 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_670 gap5_13_2_wo_657

theorem gap5_13_2_wc_672 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 10800 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_671 gap5_13_2_wo_658

theorem gap5_13_2_wc_673 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 12000 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_672 gap5_13_2_wo_659

theorem gap5_13_2_wc_674 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 13200 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_673 gap5_13_2_wo_660

theorem gap5_13_2_wc_675 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 14400 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_674 gap5_13_2_wo_661

theorem gap5_13_2_wc_676 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 15600 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_675 gap5_13_2_wo_662

theorem gap5_13_2_wc_677 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 16800 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_676 gap5_13_2_wo_663

theorem gap5_13_2_wc_678 : testOdd (walkStepPred 2 9 0 32277898575 64553989808) 17860 35719 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_677 gap5_13_2_wo_664

theorem gap5_13_2_wk_649 : walk 2 10 0 (2683+2) 32277898575 64553989808 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_678

theorem gap5_13_2_wh1_648 : (Nat.ble ((10^21-1)/2683+1) 32277898575 || walk 2 10 0 (2683+2) 32277898575 64553989808) = true := or_right_true gap5_13_2_wk_649

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_679_pl : PLift (powLoop 2683 ((10^21-1)/2683+1) (walk 2 10 0 (2683+2)) 29 32277898575 64553989808 24051412 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_679 : powLoop 2683 ((10^21-1)/2683+1) (walk 2 10 0 (2683+2)) 29 32277898575 64553989808 24051412 = true := gap5_13_2_wh2_679_pl.down

theorem gap5_13_2_wp2683_647 : powLoop 2683 ((10^21-1)/2683+1) (walk 2 10 0 (2683+2)) 30 12030525 24051412 24051412 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_648 gap5_13_2_wh2_679

theorem gap5_13_2_wo_646 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1 2683 = true := testOdd_one (or_right_true gap5_13_2_wp2683_647)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_680_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 53 2685 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_680 : testOdd (walkStepPred 2 10 1 12030525 24051412) 53 2685 = true := gap5_13_2_wo_680_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_685_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 23577 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_685 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 23577 = true := gap5_13_2_wo_685_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_686_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 25977 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_686 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 25977 = true := gap5_13_2_wo_686_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_687_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 28377 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_687 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 28377 = true := gap5_13_2_wo_687_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_688_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 30777 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_688 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 30777 = true := gap5_13_2_wo_688_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_689_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 33177 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_689 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 33177 = true := gap5_13_2_wo_689_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_690_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 35577 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_690 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 35577 = true := gap5_13_2_wo_690_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_691_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 37977 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_691 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 37977 = true := gap5_13_2_wo_691_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_692_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 40377 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_692 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 40377 = true := gap5_13_2_wo_692_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_693_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 42777 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_693 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 1200 42777 = true := gap5_13_2_wo_693_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_694_pl : PLift (testOdd (walkStepPred 2 9 0 33577195275 67151542304) 990 45177 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_694 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 990 45177 = true := gap5_13_2_wo_694_pl.down

theorem gap5_13_2_wc_695 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 2400 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_685 gap5_13_2_wo_686

theorem gap5_13_2_wc_696 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 3600 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_695 gap5_13_2_wo_687

theorem gap5_13_2_wc_697 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 4800 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_696 gap5_13_2_wo_688

theorem gap5_13_2_wc_698 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 6000 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_697 gap5_13_2_wo_689

theorem gap5_13_2_wc_699 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 7200 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_698 gap5_13_2_wo_690

theorem gap5_13_2_wc_700 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 8400 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_699 gap5_13_2_wo_691

theorem gap5_13_2_wc_701 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 9600 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_700 gap5_13_2_wo_692

theorem gap5_13_2_wc_702 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 10800 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_701 gap5_13_2_wo_693

theorem gap5_13_2_wc_703 : testOdd (walkStepPred 2 9 0 33577195275 67151542304) 11790 23577 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_702 gap5_13_2_wo_694

theorem gap5_13_2_wk_684 : walk 2 10 0 (2791+2) 33577195275 67151542304 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_703

theorem gap5_13_2_wh1_683 : (Nat.ble ((10^21-1)/2791+1) 33577195275 || walk 2 10 0 (2791+2) 33577195275 67151542304) = true := or_right_true gap5_13_2_wk_684

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_704_pl : PLift (powLoop 2791 ((10^21-1)/2791+1) (walk 2 10 0 (2791+2)) 29 33577195275 67151542304 24051412 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_704 : powLoop 2791 ((10^21-1)/2791+1) (walk 2 10 0 (2791+2)) 29 33577195275 67151542304 24051412 = true := gap5_13_2_wh2_704_pl.down

theorem gap5_13_2_wp2791_682 : powLoop 2791 ((10^21-1)/2791+1) (walk 2 10 0 (2791+2)) 30 12030525 24051412 24051412 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_683 gap5_13_2_wh2_704

theorem gap5_13_2_wo_681 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1 2791 = true := testOdd_one (or_right_true gap5_13_2_wp2791_682)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_705_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 32 2793 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_705 : testOdd (walkStepPred 2 10 1 12030525 24051412) 32 2793 = true := gap5_13_2_wo_705_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_710_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 19729 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_710 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 19729 = true := gap5_13_2_wo_710_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_711_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 22129 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_711 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 22129 = true := gap5_13_2_wo_711_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_712_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 24529 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_712 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 24529 = true := gap5_13_2_wo_712_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_713_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 26929 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_713 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 26929 = true := gap5_13_2_wo_713_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_714_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 29329 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_714 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 29329 = true := gap5_13_2_wo_714_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_715_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 31729 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_715 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 31729 = true := gap5_13_2_wo_715_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_716_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 34129 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_716 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 34129 = true := gap5_13_2_wo_716_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_717_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 36529 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_717 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 1200 36529 = true := gap5_13_2_wo_717_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_718_pl : PLift (testOdd (walkStepPred 2 9 0 34371209925 68738935496) 265 38929 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_718 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 265 38929 = true := gap5_13_2_wo_718_pl.down

theorem gap5_13_2_wc_719 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 2400 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_710 gap5_13_2_wo_711

theorem gap5_13_2_wc_720 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 3600 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_719 gap5_13_2_wo_712

theorem gap5_13_2_wc_721 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 4800 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_720 gap5_13_2_wo_713

theorem gap5_13_2_wc_722 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 6000 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_721 gap5_13_2_wo_714

theorem gap5_13_2_wc_723 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 7200 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_722 gap5_13_2_wo_715

theorem gap5_13_2_wc_724 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 8400 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_723 gap5_13_2_wo_716

theorem gap5_13_2_wc_725 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 9600 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_724 gap5_13_2_wo_717

theorem gap5_13_2_wc_726 : testOdd (walkStepPred 2 9 0 34371209925 68738935496) 9865 19729 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_725 gap5_13_2_wo_718

theorem gap5_13_2_wk_709 : walk 2 10 0 (2857+2) 34371209925 68738935496 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_726

theorem gap5_13_2_wh1_708 : (Nat.ble ((10^21-1)/2857+1) 34371209925 || walk 2 10 0 (2857+2) 34371209925 68738935496) = true := or_right_true gap5_13_2_wk_709

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_727_pl : PLift (powLoop 2857 ((10^21-1)/2857+1) (walk 2 10 0 (2857+2)) 29 34371209925 68738935496 24051412 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_727 : powLoop 2857 ((10^21-1)/2857+1) (walk 2 10 0 (2857+2)) 29 34371209925 68738935496 24051412 = true := gap5_13_2_wh2_727_pl.down

theorem gap5_13_2_wp2857_707 : powLoop 2857 ((10^21-1)/2857+1) (walk 2 10 0 (2857+2)) 30 12030525 24051412 24051412 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_708 gap5_13_2_wh2_727

theorem gap5_13_2_wo_706 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1 2857 = true := testOdd_one (or_right_true gap5_13_2_wp2857_707)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_728_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 89 2859 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_728 : testOdd (walkStepPred 2 10 1 12030525 24051412) 89 2859 = true := gap5_13_2_wo_728_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_729_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 72 3037 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_729 : testOdd (walkStepPred 2 10 1 12030525 24051412) 72 3037 = true := gap5_13_2_wo_729_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_730_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 3 3181 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_730 : testOdd (walkStepPred 2 10 1 12030525 24051412) 3 3181 = true := gap5_13_2_wo_730_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_731_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 42 3187 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_731 : testOdd (walkStepPred 2 10 1 12030525 24051412) 42 3187 = true := gap5_13_2_wo_731_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_732_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 21 3271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_732 : testOdd (walkStepPred 2 10 1 12030525 24051412) 21 3271 = true := gap5_13_2_wo_732_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_733_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 162 3313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_733 : testOdd (walkStepPred 2 10 1 12030525 24051412) 162 3313 = true := gap5_13_2_wo_733_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_734_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 153 3637 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_734 : testOdd (walkStepPred 2 10 1 12030525 24051412) 153 3637 = true := gap5_13_2_wo_734_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_735_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 159 3943 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_735 : testOdd (walkStepPred 2 10 1 12030525 24051412) 159 3943 = true := gap5_13_2_wo_735_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_736_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 266 4261 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_736 : testOdd (walkStepPred 2 10 1 12030525 24051412) 266 4261 = true := gap5_13_2_wo_736_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_737_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 907 4793 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_737 : testOdd (walkStepPred 2 10 1 12030525 24051412) 907 4793 = true := gap5_13_2_wo_737_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_738_pl : PLift (testOdd (walkStepPred 2 10 1 12030525 24051412) 442 6607 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_738 : testOdd (walkStepPred 2 10 1 12030525 24051412) 442 6607 = true := gap5_13_2_wo_738_pl.down

theorem gap5_13_2_wc_739 : testOdd (walkStepPred 2 10 1 12030525 24051412) 31 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_472 gap5_13_2_wo_473

theorem gap5_13_2_wc_740 : testOdd (walkStepPred 2 10 1 12030525 24051412) 75 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_739 gap5_13_2_wo_565

theorem gap5_13_2_wc_741 : testOdd (walkStepPred 2 10 1 12030525 24051412) 76 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_740 gap5_13_2_wo_566

theorem gap5_13_2_wc_742 : testOdd (walkStepPred 2 10 1 12030525 24051412) 87 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_741 gap5_13_2_wo_608

theorem gap5_13_2_wc_743 : testOdd (walkStepPred 2 10 1 12030525 24051412) 88 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_742 gap5_13_2_wo_609

theorem gap5_13_2_wc_744 : testOdd (walkStepPred 2 10 1 12030525 24051412) 93 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_743 gap5_13_2_wo_645

theorem gap5_13_2_wc_745 : testOdd (walkStepPred 2 10 1 12030525 24051412) 94 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_744 gap5_13_2_wo_646

theorem gap5_13_2_wc_746 : testOdd (walkStepPred 2 10 1 12030525 24051412) 147 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_745 gap5_13_2_wo_680

theorem gap5_13_2_wc_747 : testOdd (walkStepPred 2 10 1 12030525 24051412) 148 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_746 gap5_13_2_wo_681

theorem gap5_13_2_wc_748 : testOdd (walkStepPred 2 10 1 12030525 24051412) 180 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_747 gap5_13_2_wo_705

theorem gap5_13_2_wc_749 : testOdd (walkStepPred 2 10 1 12030525 24051412) 181 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_748 gap5_13_2_wo_706

theorem gap5_13_2_wc_750 : testOdd (walkStepPred 2 10 1 12030525 24051412) 270 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_749 gap5_13_2_wo_728

theorem gap5_13_2_wc_751 : testOdd (walkStepPred 2 10 1 12030525 24051412) 342 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_750 gap5_13_2_wo_729

theorem gap5_13_2_wc_752 : testOdd (walkStepPred 2 10 1 12030525 24051412) 345 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_751 gap5_13_2_wo_730

theorem gap5_13_2_wc_753 : testOdd (walkStepPred 2 10 1 12030525 24051412) 387 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_752 gap5_13_2_wo_731

theorem gap5_13_2_wc_754 : testOdd (walkStepPred 2 10 1 12030525 24051412) 408 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_753 gap5_13_2_wo_732

theorem gap5_13_2_wc_755 : testOdd (walkStepPred 2 10 1 12030525 24051412) 570 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_754 gap5_13_2_wo_733

theorem gap5_13_2_wc_756 : testOdd (walkStepPred 2 10 1 12030525 24051412) 723 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_755 gap5_13_2_wo_734

theorem gap5_13_2_wc_757 : testOdd (walkStepPred 2 10 1 12030525 24051412) 882 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_756 gap5_13_2_wo_735

theorem gap5_13_2_wc_758 : testOdd (walkStepPred 2 10 1 12030525 24051412) 1148 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_757 gap5_13_2_wo_736

theorem gap5_13_2_wc_759 : testOdd (walkStepPred 2 10 1 12030525 24051412) 2055 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_758 gap5_13_2_wo_737

theorem gap5_13_2_wc_760 : testOdd (walkStepPred 2 10 1 12030525 24051412) 2497 2497 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_759 gap5_13_2_wo_738

theorem gap5_13_2_wk_471 : walk 2 11 1 (457+2) 12030525 24051412 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_760

theorem gap5_13_2_wh1_470 : (Nat.ble ((10^21-1)/457+1) 12030525 || walk 2 11 1 (457+2) 12030525 24051412) = true := or_right_true gap5_13_2_wk_471

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_761_pl : PLift (powLoop 457 ((10^21-1)/457+1) (walk 2 11 1 (457+2)) 29 12030525 24051412 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_761 : powLoop 457 ((10^21-1)/457+1) (walk 2 11 1 (457+2)) 29 12030525 24051412 52514 = true := gap5_13_2_wh2_761_pl.down

theorem gap5_13_2_wp457_469 : powLoop 457 ((10^21-1)/457+1) (walk 2 11 1 (457+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_470 gap5_13_2_wh2_761

theorem gap5_13_2_wo_468 : testOdd (walkStepPred 2 11 2 26325 52514) 1 457 = true := testOdd_one (or_right_true gap5_13_2_wp457_469)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_762_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 459 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_762 : testOdd (walkStepPred 2 11 2 26325 52514) 2 459 = true := gap5_13_2_wo_762_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_767_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 53 2331 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_767 : testOdd (walkStepPred 2 10 1 12188475 24366496) 53 2331 = true := gap5_13_2_wo_767_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_772_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 53525 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_772 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 53525 = true := gap5_13_2_wo_772_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_773_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 55925 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_773 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 55925 = true := gap5_13_2_wo_773_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_774_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 58325 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_774 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 58325 = true := gap5_13_2_wo_774_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_775_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 60725 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_775 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 60725 = true := gap5_13_2_wo_775_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_776_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 63125 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_776 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 63125 = true := gap5_13_2_wo_776_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_777_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 65525 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_777 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 65525 = true := gap5_13_2_wo_777_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_778_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 67925 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_778 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 67925 = true := gap5_13_2_wo_778_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_779_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 70325 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_779 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 70325 = true := gap5_13_2_wo_779_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_780_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 72725 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_780 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 72725 = true := gap5_13_2_wo_780_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_781_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 75125 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_781 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 75125 = true := gap5_13_2_wo_781_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_782_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 77525 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_782 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 77525 = true := gap5_13_2_wo_782_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_783_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 79925 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_783 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 79925 = true := gap5_13_2_wo_783_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_784_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 82325 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_784 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 82325 = true := gap5_13_2_wo_784_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_785_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 84725 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_785 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 84725 = true := gap5_13_2_wo_785_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_786_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 87125 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_786 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 87125 = true := gap5_13_2_wo_786_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_787_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 89525 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_787 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 89525 = true := gap5_13_2_wo_787_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_788_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 91925 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_788 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 91925 = true := gap5_13_2_wo_788_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_789_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 94325 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_789 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 94325 = true := gap5_13_2_wo_789_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_790_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 96725 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_790 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 96725 = true := gap5_13_2_wo_790_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_791_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 99125 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_791 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 99125 = true := gap5_13_2_wo_791_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_792_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 101525 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_792 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 101525 = true := gap5_13_2_wo_792_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_793_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 103925 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_793 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 1200 103925 = true := gap5_13_2_wo_793_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_794_pl : PLift (testOdd (walkStepPred 2 9 0 29703313575 59405517248) 363 106325 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_794 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 363 106325 = true := gap5_13_2_wo_794_pl.down

theorem gap5_13_2_wc_795 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 2400 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_772 gap5_13_2_wo_773

theorem gap5_13_2_wc_796 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 3600 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_795 gap5_13_2_wo_774

theorem gap5_13_2_wc_797 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 4800 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_796 gap5_13_2_wo_775

theorem gap5_13_2_wc_798 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 6000 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_797 gap5_13_2_wo_776

theorem gap5_13_2_wc_799 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 7200 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_798 gap5_13_2_wo_777

theorem gap5_13_2_wc_800 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 8400 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_799 gap5_13_2_wo_778

theorem gap5_13_2_wc_801 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 9600 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_800 gap5_13_2_wo_779

theorem gap5_13_2_wc_802 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 10800 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_801 gap5_13_2_wo_780

theorem gap5_13_2_wc_803 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 12000 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_802 gap5_13_2_wo_781

theorem gap5_13_2_wc_804 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 13200 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_803 gap5_13_2_wo_782

theorem gap5_13_2_wc_805 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 14400 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_804 gap5_13_2_wo_783

theorem gap5_13_2_wc_806 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 15600 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_805 gap5_13_2_wo_784

theorem gap5_13_2_wc_807 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 16800 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_806 gap5_13_2_wo_785

theorem gap5_13_2_wc_808 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 18000 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_807 gap5_13_2_wo_786

theorem gap5_13_2_wc_809 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 19200 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_808 gap5_13_2_wo_787

theorem gap5_13_2_wc_810 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 20400 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_809 gap5_13_2_wo_788

theorem gap5_13_2_wc_811 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 21600 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_810 gap5_13_2_wo_789

theorem gap5_13_2_wc_812 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 22800 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_811 gap5_13_2_wo_790

theorem gap5_13_2_wc_813 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 24000 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_812 gap5_13_2_wo_791

theorem gap5_13_2_wc_814 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 25200 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_813 gap5_13_2_wo_792

theorem gap5_13_2_wc_815 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 26400 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_814 gap5_13_2_wo_793

theorem gap5_13_2_wc_816 : testOdd (walkStepPred 2 9 0 29703313575 59405517248) 26763 53525 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_815 gap5_13_2_wo_794

theorem gap5_13_2_wk_771 : walk 2 10 0 (2437+2) 29703313575 59405517248 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_816

theorem gap5_13_2_wh1_770 : (Nat.ble ((10^21-1)/2437+1) 29703313575 || walk 2 10 0 (2437+2) 29703313575 59405517248) = true := or_right_true gap5_13_2_wk_771

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_817_pl : PLift (powLoop 2437 ((10^21-1)/2437+1) (walk 2 10 0 (2437+2)) 29 29703313575 59405517248 24366496 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_817 : powLoop 2437 ((10^21-1)/2437+1) (walk 2 10 0 (2437+2)) 29 29703313575 59405517248 24366496 = true := gap5_13_2_wh2_817_pl.down

theorem gap5_13_2_wp2437_769 : powLoop 2437 ((10^21-1)/2437+1) (walk 2 10 0 (2437+2)) 30 12188475 24366496 24366496 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_770 gap5_13_2_wh2_817

theorem gap5_13_2_wo_768 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1 2437 = true := testOdd_one (or_right_true gap5_13_2_wp2437_769)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_818_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 14 2439 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_818 : testOdd (walkStepPred 2 10 1 12188475 24366496) 14 2439 = true := gap5_13_2_wo_818_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_823_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 42245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_823 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 42245 = true := gap5_13_2_wo_823_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_824_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 44645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_824 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 44645 = true := gap5_13_2_wo_824_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_825_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 47045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_825 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 47045 = true := gap5_13_2_wo_825_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_826_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 49445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_826 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 49445 = true := gap5_13_2_wo_826_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_827_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 51845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_827 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 51845 = true := gap5_13_2_wo_827_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_828_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 54245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_828 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 54245 = true := gap5_13_2_wo_828_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_829_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 56645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_829 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 56645 = true := gap5_13_2_wo_829_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_830_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 59045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_830 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 59045 = true := gap5_13_2_wo_830_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_831_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 61445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_831 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 61445 = true := gap5_13_2_wo_831_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_832_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 63845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_832 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 63845 = true := gap5_13_2_wo_832_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_833_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 66245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_833 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 66245 = true := gap5_13_2_wo_833_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_834_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 68645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_834 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 68645 = true := gap5_13_2_wo_834_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_835_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 71045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_835 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 71045 = true := gap5_13_2_wo_835_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_836_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 73445 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_836 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 73445 = true := gap5_13_2_wo_836_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_837_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 75845 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_837 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 75845 = true := gap5_13_2_wo_837_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_838_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 78245 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_838 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 78245 = true := gap5_13_2_wo_838_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_839_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 80645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_839 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 1200 80645 = true := gap5_13_2_wo_839_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_840_pl : PLift (testOdd (walkStepPred 2 9 0 30068967825 60136512128) 724 83045 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_840 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 724 83045 = true := gap5_13_2_wo_840_pl.down

theorem gap5_13_2_wc_841 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 2400 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_823 gap5_13_2_wo_824

theorem gap5_13_2_wc_842 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 3600 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_841 gap5_13_2_wo_825

theorem gap5_13_2_wc_843 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 4800 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_842 gap5_13_2_wo_826

theorem gap5_13_2_wc_844 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 6000 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_843 gap5_13_2_wo_827

theorem gap5_13_2_wc_845 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 7200 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_844 gap5_13_2_wo_828

theorem gap5_13_2_wc_846 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 8400 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_845 gap5_13_2_wo_829

theorem gap5_13_2_wc_847 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 9600 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_846 gap5_13_2_wo_830

theorem gap5_13_2_wc_848 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 10800 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_847 gap5_13_2_wo_831

theorem gap5_13_2_wc_849 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 12000 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_848 gap5_13_2_wo_832

theorem gap5_13_2_wc_850 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 13200 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_849 gap5_13_2_wo_833

theorem gap5_13_2_wc_851 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 14400 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_850 gap5_13_2_wo_834

theorem gap5_13_2_wc_852 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 15600 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_851 gap5_13_2_wo_835

theorem gap5_13_2_wc_853 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 16800 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_852 gap5_13_2_wo_836

theorem gap5_13_2_wc_854 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 18000 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_853 gap5_13_2_wo_837

theorem gap5_13_2_wc_855 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 19200 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_854 gap5_13_2_wo_838

theorem gap5_13_2_wc_856 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 20400 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_855 gap5_13_2_wo_839

theorem gap5_13_2_wc_857 : testOdd (walkStepPred 2 9 0 30068967825 60136512128) 21124 42245 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_856 gap5_13_2_wo_840

theorem gap5_13_2_wk_822 : walk 2 10 0 (2467+2) 30068967825 60136512128 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_857

theorem gap5_13_2_wh1_821 : (Nat.ble ((10^21-1)/2467+1) 30068967825 || walk 2 10 0 (2467+2) 30068967825 60136512128) = true := or_right_true gap5_13_2_wk_822

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_858_pl : PLift (powLoop 2467 ((10^21-1)/2467+1) (walk 2 10 0 (2467+2)) 29 30068967825 60136512128 24366496 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_858 : powLoop 2467 ((10^21-1)/2467+1) (walk 2 10 0 (2467+2)) 29 30068967825 60136512128 24366496 = true := gap5_13_2_wh2_858_pl.down

theorem gap5_13_2_wp2467_820 : powLoop 2467 ((10^21-1)/2467+1) (walk 2 10 0 (2467+2)) 30 12188475 24366496 24366496 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_821 gap5_13_2_wh2_858

theorem gap5_13_2_wo_819 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1 2467 = true := testOdd_one (or_right_true gap5_13_2_wp2467_820)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_859_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 2 2469 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_859 : testOdd (walkStepPred 2 10 1 12188475 24366496) 2 2469 = true := gap5_13_2_wo_859_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_864_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 40561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_864 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 40561 = true := gap5_13_2_wo_864_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_865_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 42961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_865 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 42961 = true := gap5_13_2_wo_865_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_866_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 45361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_866 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 45361 = true := gap5_13_2_wo_866_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_867_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 47761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_867 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 47761 = true := gap5_13_2_wo_867_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_868_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 50161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_868 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 50161 = true := gap5_13_2_wo_868_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_869_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 52561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_869 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 52561 = true := gap5_13_2_wo_869_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_870_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 54961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_870 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 54961 = true := gap5_13_2_wo_870_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_871_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 57361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_871 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 57361 = true := gap5_13_2_wo_871_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_872_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 59761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_872 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 59761 = true := gap5_13_2_wo_872_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_873_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 62161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_873 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 62161 = true := gap5_13_2_wo_873_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_874_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 64561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_874 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 64561 = true := gap5_13_2_wo_874_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_875_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 66961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_875 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 66961 = true := gap5_13_2_wo_875_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_876_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 69361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_876 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 69361 = true := gap5_13_2_wo_876_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_877_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 71761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_877 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 71761 = true := gap5_13_2_wo_877_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_878_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 74161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_878 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 74161 = true := gap5_13_2_wo_878_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_879_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 76561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_879 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1200 76561 = true := gap5_13_2_wo_879_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_880_pl : PLift (testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1082 78961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_880 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 1082 78961 = true := gap5_13_2_wo_880_pl.down

theorem gap5_13_2_wc_881 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 2400 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_864 gap5_13_2_wo_865

theorem gap5_13_2_wc_882 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 3600 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_881 gap5_13_2_wo_866

theorem gap5_13_2_wc_883 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 4800 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_882 gap5_13_2_wo_867

theorem gap5_13_2_wc_884 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 6000 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_883 gap5_13_2_wo_868

theorem gap5_13_2_wc_885 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 7200 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_884 gap5_13_2_wo_869

theorem gap5_13_2_wc_886 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 8400 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_885 gap5_13_2_wo_870

theorem gap5_13_2_wc_887 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 9600 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_886 gap5_13_2_wo_871

theorem gap5_13_2_wc_888 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 10800 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_887 gap5_13_2_wo_872

theorem gap5_13_2_wc_889 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 12000 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_888 gap5_13_2_wo_873

theorem gap5_13_2_wc_890 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 13200 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_889 gap5_13_2_wo_874

theorem gap5_13_2_wc_891 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 14400 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_890 gap5_13_2_wo_875

theorem gap5_13_2_wc_892 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 15600 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_891 gap5_13_2_wo_876

theorem gap5_13_2_wc_893 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 16800 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_892 gap5_13_2_wo_877

theorem gap5_13_2_wc_894 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 18000 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_893 gap5_13_2_wo_878

theorem gap5_13_2_wc_895 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 19200 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_894 gap5_13_2_wo_879

theorem gap5_13_2_wc_896 : testOdd (walkStepPred 2 9 0 30142098675 60282711104) 20282 40561 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_895 gap5_13_2_wo_880

theorem gap5_13_2_wk_863 : walk 2 10 0 (2473+2) 30142098675 60282711104 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_896

theorem gap5_13_2_wh1_862 : (Nat.ble ((10^21-1)/2473+1) 30142098675 || walk 2 10 0 (2473+2) 30142098675 60282711104) = true := or_right_true gap5_13_2_wk_863

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_897_pl : PLift (powLoop 2473 ((10^21-1)/2473+1) (walk 2 10 0 (2473+2)) 29 30142098675 60282711104 24366496 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_897 : powLoop 2473 ((10^21-1)/2473+1) (walk 2 10 0 (2473+2)) 29 30142098675 60282711104 24366496 = true := gap5_13_2_wh2_897_pl.down

theorem gap5_13_2_wp2473_861 : powLoop 2473 ((10^21-1)/2473+1) (walk 2 10 0 (2473+2)) 30 12188475 24366496 24366496 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_862 gap5_13_2_wh2_897

theorem gap5_13_2_wo_860 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1 2473 = true := testOdd_one (or_right_true gap5_13_2_wp2473_861)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_898_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 14 2475 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_898 : testOdd (walkStepPred 2 10 1 12188475 24366496) 14 2475 = true := gap5_13_2_wo_898_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_903_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 33901 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_903 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 33901 = true := gap5_13_2_wo_903_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_904_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 36301 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_904 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 36301 = true := gap5_13_2_wo_904_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_905_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 38701 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_905 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 38701 = true := gap5_13_2_wo_905_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_906_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 41101 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_906 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 41101 = true := gap5_13_2_wo_906_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_907_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 43501 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_907 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 43501 = true := gap5_13_2_wo_907_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_908_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 45901 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_908 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 45901 = true := gap5_13_2_wo_908_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_909_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 48301 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_909 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 48301 = true := gap5_13_2_wo_909_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_910_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 50701 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_910 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 50701 = true := gap5_13_2_wo_910_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_911_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 53101 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_911 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 53101 = true := gap5_13_2_wo_911_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_912_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 55501 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_912 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 55501 = true := gap5_13_2_wo_912_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_913_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 57901 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_913 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 57901 = true := gap5_13_2_wo_913_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_914_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 60301 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_914 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 60301 = true := gap5_13_2_wo_914_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_915_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 62701 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_915 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 62701 = true := gap5_13_2_wo_915_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_916_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 65101 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_916 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 1200 65101 = true := gap5_13_2_wo_916_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_917_pl : PLift (testOdd (walkStepPred 2 9 0 30507752925 61013705984) 151 67501 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_917 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 151 67501 = true := gap5_13_2_wo_917_pl.down

theorem gap5_13_2_wc_918 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 2400 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_903 gap5_13_2_wo_904

theorem gap5_13_2_wc_919 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 3600 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_918 gap5_13_2_wo_905

theorem gap5_13_2_wc_920 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 4800 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_919 gap5_13_2_wo_906

theorem gap5_13_2_wc_921 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 6000 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_920 gap5_13_2_wo_907

theorem gap5_13_2_wc_922 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 7200 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_921 gap5_13_2_wo_908

theorem gap5_13_2_wc_923 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 8400 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_922 gap5_13_2_wo_909

theorem gap5_13_2_wc_924 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 9600 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_923 gap5_13_2_wo_910

theorem gap5_13_2_wc_925 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 10800 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_924 gap5_13_2_wo_911

theorem gap5_13_2_wc_926 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 12000 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_925 gap5_13_2_wo_912

theorem gap5_13_2_wc_927 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 13200 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_926 gap5_13_2_wo_913

theorem gap5_13_2_wc_928 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 14400 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_927 gap5_13_2_wo_914

theorem gap5_13_2_wc_929 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 15600 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_928 gap5_13_2_wo_915

theorem gap5_13_2_wc_930 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 16800 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_929 gap5_13_2_wo_916

theorem gap5_13_2_wc_931 : testOdd (walkStepPred 2 9 0 30507752925 61013705984) 16951 33901 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_930 gap5_13_2_wo_917

theorem gap5_13_2_wk_902 : walk 2 10 0 (2503+2) 30507752925 61013705984 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_931

theorem gap5_13_2_wh1_901 : (Nat.ble ((10^21-1)/2503+1) 30507752925 || walk 2 10 0 (2503+2) 30507752925 61013705984) = true := or_right_true gap5_13_2_wk_902

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_932_pl : PLift (powLoop 2503 ((10^21-1)/2503+1) (walk 2 10 0 (2503+2)) 29 30507752925 61013705984 24366496 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_932 : powLoop 2503 ((10^21-1)/2503+1) (walk 2 10 0 (2503+2)) 29 30507752925 61013705984 24366496 = true := gap5_13_2_wh2_932_pl.down

theorem gap5_13_2_wp2503_900 : powLoop 2503 ((10^21-1)/2503+1) (walk 2 10 0 (2503+2)) 30 12188475 24366496 24366496 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_901 gap5_13_2_wh2_932

theorem gap5_13_2_wo_899 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1 2503 = true := testOdd_one (or_right_true gap5_13_2_wp2503_900)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_933_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 23 2505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_933 : testOdd (walkStepPred 2 10 1 12188475 24366496) 23 2505 = true := gap5_13_2_wo_933_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_938_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 27017 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_938 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 27017 = true := gap5_13_2_wo_938_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_939_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 29417 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_939 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 29417 = true := gap5_13_2_wo_939_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_940_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 31817 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_940 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 31817 = true := gap5_13_2_wo_940_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_941_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 34217 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_941 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 34217 = true := gap5_13_2_wo_941_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_942_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 36617 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_942 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 36617 = true := gap5_13_2_wo_942_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_943_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 39017 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_943 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 39017 = true := gap5_13_2_wo_943_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_944_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 41417 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_944 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 41417 = true := gap5_13_2_wo_944_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_945_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 43817 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_945 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 43817 = true := gap5_13_2_wo_945_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_946_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 46217 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_946 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 46217 = true := gap5_13_2_wo_946_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_947_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 48617 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_947 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 48617 = true := gap5_13_2_wo_947_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_948_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 51017 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_948 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 1200 51017 = true := gap5_13_2_wo_948_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_949_pl : PLift (testOdd (walkStepPred 2 9 0 31092799725 62183297792) 310 53417 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_949 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 310 53417 = true := gap5_13_2_wo_949_pl.down

theorem gap5_13_2_wc_950 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 2400 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_938 gap5_13_2_wo_939

theorem gap5_13_2_wc_951 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 3600 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_950 gap5_13_2_wo_940

theorem gap5_13_2_wc_952 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 4800 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_951 gap5_13_2_wo_941

theorem gap5_13_2_wc_953 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 6000 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_952 gap5_13_2_wo_942

theorem gap5_13_2_wc_954 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 7200 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_953 gap5_13_2_wo_943

theorem gap5_13_2_wc_955 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 8400 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_954 gap5_13_2_wo_944

theorem gap5_13_2_wc_956 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 9600 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_955 gap5_13_2_wo_945

theorem gap5_13_2_wc_957 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 10800 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_956 gap5_13_2_wo_946

theorem gap5_13_2_wc_958 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 12000 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_957 gap5_13_2_wo_947

theorem gap5_13_2_wc_959 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 13200 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_958 gap5_13_2_wo_948

theorem gap5_13_2_wc_960 : testOdd (walkStepPred 2 9 0 31092799725 62183297792) 13510 27017 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_959 gap5_13_2_wo_949

theorem gap5_13_2_wk_937 : walk 2 10 0 (2551+2) 31092799725 62183297792 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_960

theorem gap5_13_2_wh1_936 : (Nat.ble ((10^21-1)/2551+1) 31092799725 || walk 2 10 0 (2551+2) 31092799725 62183297792) = true := or_right_true gap5_13_2_wk_937

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_961_pl : PLift (powLoop 2551 ((10^21-1)/2551+1) (walk 2 10 0 (2551+2)) 29 31092799725 62183297792 24366496 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_961 : powLoop 2551 ((10^21-1)/2551+1) (walk 2 10 0 (2551+2)) 29 31092799725 62183297792 24366496 = true := gap5_13_2_wh2_961_pl.down

theorem gap5_13_2_wp2551_935 : powLoop 2551 ((10^21-1)/2551+1) (walk 2 10 0 (2551+2)) 30 12188475 24366496 24366496 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_936 gap5_13_2_wh2_961

theorem gap5_13_2_wo_934 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1 2551 = true := testOdd_one (or_right_true gap5_13_2_wp2551_935)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_962_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 2 2553 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_962 : testOdd (walkStepPred 2 10 1 12188475 24366496) 2 2553 = true := gap5_13_2_wo_962_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_967_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 26363 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_967 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 26363 = true := gap5_13_2_wo_967_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_968_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 28763 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_968 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 28763 = true := gap5_13_2_wo_968_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_969_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 31163 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_969 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 31163 = true := gap5_13_2_wo_969_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_970_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 33563 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_970 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 33563 = true := gap5_13_2_wo_970_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_971_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 35963 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_971 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 35963 = true := gap5_13_2_wo_971_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_972_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 38363 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_972 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 38363 = true := gap5_13_2_wo_972_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_973_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 40763 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_973 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 40763 = true := gap5_13_2_wo_973_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_974_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 43163 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_974 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 43163 = true := gap5_13_2_wo_974_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_975_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 45563 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_975 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 45563 = true := gap5_13_2_wo_975_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_976_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 47963 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_976 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1200 47963 = true := gap5_13_2_wo_976_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_977_pl : PLift (testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1182 50363 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_977 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 1182 50363 = true := gap5_13_2_wo_977_pl.down

theorem gap5_13_2_wc_978 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 2400 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_967 gap5_13_2_wo_968

theorem gap5_13_2_wc_979 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 3600 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_978 gap5_13_2_wo_969

theorem gap5_13_2_wc_980 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 4800 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_979 gap5_13_2_wo_970

theorem gap5_13_2_wc_981 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 6000 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_980 gap5_13_2_wo_971

theorem gap5_13_2_wc_982 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 7200 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_981 gap5_13_2_wo_972

theorem gap5_13_2_wc_983 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 8400 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_982 gap5_13_2_wo_973

theorem gap5_13_2_wc_984 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 9600 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_983 gap5_13_2_wo_974

theorem gap5_13_2_wc_985 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 10800 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_984 gap5_13_2_wo_975

theorem gap5_13_2_wc_986 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 12000 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_985 gap5_13_2_wo_976

theorem gap5_13_2_wc_987 : testOdd (walkStepPred 2 9 0 31165930575 62329496768) 13182 26363 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_986 gap5_13_2_wo_977

theorem gap5_13_2_wk_966 : walk 2 10 0 (2557+2) 31165930575 62329496768 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_987

theorem gap5_13_2_wh1_965 : (Nat.ble ((10^21-1)/2557+1) 31165930575 || walk 2 10 0 (2557+2) 31165930575 62329496768) = true := or_right_true gap5_13_2_wk_966

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_988_pl : PLift (powLoop 2557 ((10^21-1)/2557+1) (walk 2 10 0 (2557+2)) 29 31165930575 62329496768 24366496 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_988 : powLoop 2557 ((10^21-1)/2557+1) (walk 2 10 0 (2557+2)) 29 31165930575 62329496768 24366496 = true := gap5_13_2_wh2_988_pl.down

theorem gap5_13_2_wp2557_964 : powLoop 2557 ((10^21-1)/2557+1) (walk 2 10 0 (2557+2)) 30 12188475 24366496 24366496 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_965 gap5_13_2_wh2_988

theorem gap5_13_2_wo_963 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1 2557 = true := testOdd_one (or_right_true gap5_13_2_wp2557_964)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_989_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 72 2559 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_989 : testOdd (walkStepPred 2 10 1 12188475 24366496) 72 2559 = true := gap5_13_2_wo_989_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_990_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 5 2703 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_990 : testOdd (walkStepPred 2 10 1 12188475 24366496) 5 2703 = true := gap5_13_2_wo_990_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_991_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 42 2713 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_991 : testOdd (walkStepPred 2 10 1 12188475 24366496) 42 2713 = true := gap5_13_2_wo_991_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_992_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 30 2797 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_992 : testOdd (walkStepPred 2 10 1 12188475 24366496) 30 2797 = true := gap5_13_2_wo_992_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_993_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 15 2857 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_993 : testOdd (walkStepPred 2 10 1 12188475 24366496) 15 2857 = true := gap5_13_2_wo_993_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_994_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 57 2887 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_994 : testOdd (walkStepPred 2 10 1 12188475 24366496) 57 2887 = true := gap5_13_2_wo_994_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_995_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 93 3001 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_995 : testOdd (walkStepPred 2 10 1 12188475 24366496) 93 3001 = true := gap5_13_2_wo_995_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_996_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 63 3187 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_996 : testOdd (walkStepPred 2 10 1 12188475 24366496) 63 3187 = true := gap5_13_2_wo_996_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_997_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 240 3313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_997 : testOdd (walkStepPred 2 10 1 12188475 24366496) 240 3313 = true := gap5_13_2_wo_997_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_998_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 252 3793 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_998 : testOdd (walkStepPred 2 10 1 12188475 24366496) 252 3793 = true := gap5_13_2_wo_998_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_999_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 1169 4297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_999 : testOdd (walkStepPred 2 10 1 12188475 24366496) 1169 4297 = true := gap5_13_2_wo_999_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1000_pl : PLift (testOdd (walkStepPred 2 10 1 12188475 24366496) 181 6635 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1000 : testOdd (walkStepPred 2 10 1 12188475 24366496) 181 6635 = true := gap5_13_2_wo_1000_pl.down

theorem gap5_13_2_wc_1001 : testOdd (walkStepPred 2 10 1 12188475 24366496) 54 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_767 gap5_13_2_wo_768

theorem gap5_13_2_wc_1002 : testOdd (walkStepPred 2 10 1 12188475 24366496) 68 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1001 gap5_13_2_wo_818

theorem gap5_13_2_wc_1003 : testOdd (walkStepPred 2 10 1 12188475 24366496) 69 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1002 gap5_13_2_wo_819

theorem gap5_13_2_wc_1004 : testOdd (walkStepPred 2 10 1 12188475 24366496) 71 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1003 gap5_13_2_wo_859

theorem gap5_13_2_wc_1005 : testOdd (walkStepPred 2 10 1 12188475 24366496) 72 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1004 gap5_13_2_wo_860

theorem gap5_13_2_wc_1006 : testOdd (walkStepPred 2 10 1 12188475 24366496) 86 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1005 gap5_13_2_wo_898

theorem gap5_13_2_wc_1007 : testOdd (walkStepPred 2 10 1 12188475 24366496) 87 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1006 gap5_13_2_wo_899

theorem gap5_13_2_wc_1008 : testOdd (walkStepPred 2 10 1 12188475 24366496) 110 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1007 gap5_13_2_wo_933

theorem gap5_13_2_wc_1009 : testOdd (walkStepPred 2 10 1 12188475 24366496) 111 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1008 gap5_13_2_wo_934

theorem gap5_13_2_wc_1010 : testOdd (walkStepPred 2 10 1 12188475 24366496) 113 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1009 gap5_13_2_wo_962

theorem gap5_13_2_wc_1011 : testOdd (walkStepPred 2 10 1 12188475 24366496) 114 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1010 gap5_13_2_wo_963

theorem gap5_13_2_wc_1012 : testOdd (walkStepPred 2 10 1 12188475 24366496) 186 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1011 gap5_13_2_wo_989

theorem gap5_13_2_wc_1013 : testOdd (walkStepPred 2 10 1 12188475 24366496) 191 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1012 gap5_13_2_wo_990

theorem gap5_13_2_wc_1014 : testOdd (walkStepPred 2 10 1 12188475 24366496) 233 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1013 gap5_13_2_wo_991

theorem gap5_13_2_wc_1015 : testOdd (walkStepPred 2 10 1 12188475 24366496) 263 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1014 gap5_13_2_wo_992

theorem gap5_13_2_wc_1016 : testOdd (walkStepPred 2 10 1 12188475 24366496) 278 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1015 gap5_13_2_wo_993

theorem gap5_13_2_wc_1017 : testOdd (walkStepPred 2 10 1 12188475 24366496) 335 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1016 gap5_13_2_wo_994

theorem gap5_13_2_wc_1018 : testOdd (walkStepPred 2 10 1 12188475 24366496) 428 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1017 gap5_13_2_wo_995

theorem gap5_13_2_wc_1019 : testOdd (walkStepPred 2 10 1 12188475 24366496) 491 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1018 gap5_13_2_wo_996

theorem gap5_13_2_wc_1020 : testOdd (walkStepPred 2 10 1 12188475 24366496) 731 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1019 gap5_13_2_wo_997

theorem gap5_13_2_wc_1021 : testOdd (walkStepPred 2 10 1 12188475 24366496) 983 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1020 gap5_13_2_wo_998

theorem gap5_13_2_wc_1022 : testOdd (walkStepPred 2 10 1 12188475 24366496) 2152 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1021 gap5_13_2_wo_999

theorem gap5_13_2_wc_1023 : testOdd (walkStepPred 2 10 1 12188475 24366496) 2333 2331 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1022 gap5_13_2_wo_1000

theorem gap5_13_2_wk_766 : walk 2 11 1 (463+2) 12188475 24366496 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_1023

theorem gap5_13_2_wh1_765 : (Nat.ble ((10^21-1)/463+1) 12188475 || walk 2 11 1 (463+2) 12188475 24366496) = true := or_right_true gap5_13_2_wk_766

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_1024_pl : PLift (powLoop 463 ((10^21-1)/463+1) (walk 2 11 1 (463+2)) 29 12188475 24366496 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_1024 : powLoop 463 ((10^21-1)/463+1) (walk 2 11 1 (463+2)) 29 12188475 24366496 52514 = true := gap5_13_2_wh2_1024_pl.down

theorem gap5_13_2_wp463_764 : powLoop 463 ((10^21-1)/463+1) (walk 2 11 1 (463+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_765 gap5_13_2_wh2_1024

theorem gap5_13_2_wo_763 : testOdd (walkStepPred 2 11 2 26325 52514) 1 463 = true := testOdd_one (or_right_true gap5_13_2_wp463_764)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1025_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 465 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1025 : testOdd (walkStepPred 2 11 2 26325 52514) 11 465 = true := gap5_13_2_wo_1025_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1030_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 32 1869 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1030 : testOdd (walkStepPred 2 10 1 12820275 25626832) 32 1869 = true := gap5_13_2_wo_1030_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1035_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 55685 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1035 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 55685 = true := gap5_13_2_wo_1035_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1036_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 58085 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1036 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 58085 = true := gap5_13_2_wo_1036_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1037_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 60485 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1037 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 60485 = true := gap5_13_2_wo_1037_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1038_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 62885 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1038 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 62885 = true := gap5_13_2_wo_1038_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1039_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 65285 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1039 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 65285 = true := gap5_13_2_wo_1039_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1040_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 67685 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1040 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 67685 = true := gap5_13_2_wo_1040_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1041_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 70085 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1041 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 70085 = true := gap5_13_2_wo_1041_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1042_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 72485 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1042 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 72485 = true := gap5_13_2_wo_1042_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1043_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 74885 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1043 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 74885 = true := gap5_13_2_wo_1043_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1044_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 77285 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1044 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 77285 = true := gap5_13_2_wo_1044_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1045_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 79685 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1045 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 79685 = true := gap5_13_2_wo_1045_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1046_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 82085 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1046 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 82085 = true := gap5_13_2_wo_1046_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1047_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 84485 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1047 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 84485 = true := gap5_13_2_wo_1047_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1048_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 86885 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1048 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 86885 = true := gap5_13_2_wo_1048_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1049_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 89285 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1049 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 89285 = true := gap5_13_2_wo_1049_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1050_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 91685 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1050 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 91685 = true := gap5_13_2_wo_1050_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1051_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 94085 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1051 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 94085 = true := gap5_13_2_wo_1051_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1052_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 96485 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1052 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 96485 = true := gap5_13_2_wo_1052_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1053_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 98885 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1053 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 98885 = true := gap5_13_2_wo_1053_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1054_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 101285 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1054 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 101285 = true := gap5_13_2_wo_1054_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1055_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 103685 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1055 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 103685 = true := gap5_13_2_wo_1055_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1056_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 106085 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1056 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 106085 = true := gap5_13_2_wo_1056_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1057_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 108485 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1057 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 1200 108485 = true := gap5_13_2_wo_1057_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1058_pl : PLift (testOdd (walkStepPred 2 9 0 24781591575 49562293088) 244 110885 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1058 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 244 110885 = true := gap5_13_2_wo_1058_pl.down

theorem gap5_13_2_wc_1059 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 2400 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_1035 gap5_13_2_wo_1036

theorem gap5_13_2_wc_1060 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 3600 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1059 gap5_13_2_wo_1037

theorem gap5_13_2_wc_1061 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 4800 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1060 gap5_13_2_wo_1038

theorem gap5_13_2_wc_1062 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 6000 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1061 gap5_13_2_wo_1039

theorem gap5_13_2_wc_1063 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 7200 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1062 gap5_13_2_wo_1040

theorem gap5_13_2_wc_1064 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 8400 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1063 gap5_13_2_wo_1041

theorem gap5_13_2_wc_1065 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 9600 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1064 gap5_13_2_wo_1042

theorem gap5_13_2_wc_1066 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 10800 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1065 gap5_13_2_wo_1043

theorem gap5_13_2_wc_1067 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 12000 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1066 gap5_13_2_wo_1044

theorem gap5_13_2_wc_1068 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 13200 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1067 gap5_13_2_wo_1045

theorem gap5_13_2_wc_1069 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 14400 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1068 gap5_13_2_wo_1046

theorem gap5_13_2_wc_1070 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 15600 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1069 gap5_13_2_wo_1047

theorem gap5_13_2_wc_1071 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 16800 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1070 gap5_13_2_wo_1048

theorem gap5_13_2_wc_1072 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 18000 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1071 gap5_13_2_wo_1049

theorem gap5_13_2_wc_1073 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 19200 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1072 gap5_13_2_wo_1050

theorem gap5_13_2_wc_1074 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 20400 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1073 gap5_13_2_wo_1051

theorem gap5_13_2_wc_1075 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 21600 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1074 gap5_13_2_wo_1052

theorem gap5_13_2_wc_1076 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 22800 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1075 gap5_13_2_wo_1053

theorem gap5_13_2_wc_1077 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 24000 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1076 gap5_13_2_wo_1054

theorem gap5_13_2_wc_1078 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 25200 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1077 gap5_13_2_wo_1055

theorem gap5_13_2_wc_1079 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 26400 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1078 gap5_13_2_wo_1056

theorem gap5_13_2_wc_1080 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 27600 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1079 gap5_13_2_wo_1057

theorem gap5_13_2_wc_1081 : testOdd (walkStepPred 2 9 0 24781591575 49562293088) 27844 55685 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1080 gap5_13_2_wo_1058

theorem gap5_13_2_wk_1034 : walk 2 10 0 (1933+2) 24781591575 49562293088 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_1081

theorem gap5_13_2_wh1_1033 : (Nat.ble ((10^21-1)/1933+1) 24781591575 || walk 2 10 0 (1933+2) 24781591575 49562293088) = true := or_right_true gap5_13_2_wk_1034

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_1082_pl : PLift (powLoop 1933 ((10^21-1)/1933+1) (walk 2 10 0 (1933+2)) 29 24781591575 49562293088 25626832 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_1082 : powLoop 1933 ((10^21-1)/1933+1) (walk 2 10 0 (1933+2)) 29 24781591575 49562293088 25626832 = true := gap5_13_2_wh2_1082_pl.down

theorem gap5_13_2_wp1933_1032 : powLoop 1933 ((10^21-1)/1933+1) (walk 2 10 0 (1933+2)) 30 12820275 25626832 25626832 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_1033 gap5_13_2_wh2_1082

theorem gap5_13_2_wo_1031 : testOdd (walkStepPred 2 10 1 12820275 25626832) 1 1933 = true := testOdd_one (or_right_true gap5_13_2_wp1933_1032)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1083_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 8 1935 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1083 : testOdd (walkStepPred 2 10 1 12820275 25626832) 8 1935 = true := gap5_13_2_wo_1083_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1088_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 43997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1088 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 43997 = true := gap5_13_2_wo_1088_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1089_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 46397 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1089 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 46397 = true := gap5_13_2_wo_1089_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1090_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 48797 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1090 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 48797 = true := gap5_13_2_wo_1090_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1091_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 51197 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1091 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 51197 = true := gap5_13_2_wo_1091_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1092_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 53597 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1092 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 53597 = true := gap5_13_2_wo_1092_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1093_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 55997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1093 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 55997 = true := gap5_13_2_wo_1093_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1094_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 58397 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1094 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 58397 = true := gap5_13_2_wo_1094_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1095_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 60797 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1095 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 60797 = true := gap5_13_2_wo_1095_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1096_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 63197 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1096 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 63197 = true := gap5_13_2_wo_1096_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1097_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 65597 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1097 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 65597 = true := gap5_13_2_wo_1097_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1098_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 67997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1098 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 67997 = true := gap5_13_2_wo_1098_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1099_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 70397 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1099 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 70397 = true := gap5_13_2_wo_1099_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1100_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 72797 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1100 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 72797 = true := gap5_13_2_wo_1100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1101_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 75197 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1101 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 75197 = true := gap5_13_2_wo_1101_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1102_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 77597 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1102 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 77597 = true := gap5_13_2_wo_1102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1103_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 79997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1103 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 79997 = true := gap5_13_2_wo_1103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1104_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 82397 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1104 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 82397 = true := gap5_13_2_wo_1104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1105_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 84797 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1105 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 1200 84797 = true := gap5_13_2_wo_1105_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1106_pl : PLift (testOdd (walkStepPred 2 9 0 25012356525 50023576064) 400 87197 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1106 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 400 87197 = true := gap5_13_2_wo_1106_pl.down

theorem gap5_13_2_wc_1107 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 2400 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_1088 gap5_13_2_wo_1089

theorem gap5_13_2_wc_1108 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 3600 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1107 gap5_13_2_wo_1090

theorem gap5_13_2_wc_1109 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 4800 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1108 gap5_13_2_wo_1091

theorem gap5_13_2_wc_1110 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 6000 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1109 gap5_13_2_wo_1092

theorem gap5_13_2_wc_1111 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 7200 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1110 gap5_13_2_wo_1093

theorem gap5_13_2_wc_1112 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 8400 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1111 gap5_13_2_wo_1094

theorem gap5_13_2_wc_1113 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 9600 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1112 gap5_13_2_wo_1095

theorem gap5_13_2_wc_1114 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 10800 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1113 gap5_13_2_wo_1096

theorem gap5_13_2_wc_1115 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 12000 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1114 gap5_13_2_wo_1097

theorem gap5_13_2_wc_1116 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 13200 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1115 gap5_13_2_wo_1098

theorem gap5_13_2_wc_1117 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 14400 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1116 gap5_13_2_wo_1099

theorem gap5_13_2_wc_1118 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 15600 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1117 gap5_13_2_wo_1100

theorem gap5_13_2_wc_1119 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 16800 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1118 gap5_13_2_wo_1101

theorem gap5_13_2_wc_1120 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 18000 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1119 gap5_13_2_wo_1102

theorem gap5_13_2_wc_1121 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 19200 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1120 gap5_13_2_wo_1103

theorem gap5_13_2_wc_1122 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 20400 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1121 gap5_13_2_wo_1104

theorem gap5_13_2_wc_1123 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 21600 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1122 gap5_13_2_wo_1105

theorem gap5_13_2_wc_1124 : testOdd (walkStepPred 2 9 0 25012356525 50023576064) 22000 43997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1123 gap5_13_2_wo_1106

theorem gap5_13_2_wk_1087 : walk 2 10 0 (1951+2) 25012356525 50023576064 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_1124

theorem gap5_13_2_wh1_1086 : (Nat.ble ((10^21-1)/1951+1) 25012356525 || walk 2 10 0 (1951+2) 25012356525 50023576064) = true := or_right_true gap5_13_2_wk_1087

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_1125_pl : PLift (powLoop 1951 ((10^21-1)/1951+1) (walk 2 10 0 (1951+2)) 29 25012356525 50023576064 25626832 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_1125 : powLoop 1951 ((10^21-1)/1951+1) (walk 2 10 0 (1951+2)) 29 25012356525 50023576064 25626832 = true := gap5_13_2_wh2_1125_pl.down

theorem gap5_13_2_wp1951_1085 : powLoop 1951 ((10^21-1)/1951+1) (walk 2 10 0 (1951+2)) 30 12820275 25626832 25626832 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_1086 gap5_13_2_wh2_1125

theorem gap5_13_2_wo_1084 : testOdd (walkStepPred 2 10 1 12820275 25626832) 1 1951 = true := testOdd_one (or_right_true gap5_13_2_wp1951_1085)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1126_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 149 1953 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1126 : testOdd (walkStepPred 2 10 1 12820275 25626832) 149 1953 = true := gap5_13_2_wo_1126_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1127_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 30 2251 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1127 : testOdd (walkStepPred 2 10 1 12820275 25626832) 30 2251 = true := gap5_13_2_wo_1127_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1128_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 33 2311 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1128 : testOdd (walkStepPred 2 10 1 12820275 25626832) 33 2311 = true := gap5_13_2_wo_1128_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1129_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 45 2377 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1129 : testOdd (walkStepPred 2 10 1 12820275 25626832) 45 2377 = true := gap5_13_2_wo_1129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1130_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 18 2467 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1130 : testOdd (walkStepPred 2 10 1 12820275 25626832) 18 2467 = true := gap5_13_2_wo_1130_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1131_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 132 2503 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1131 : testOdd (walkStepPred 2 10 1 12820275 25626832) 132 2503 = true := gap5_13_2_wo_1131_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1132_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 42 2767 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1132 : testOdd (walkStepPred 2 10 1 12820275 25626832) 42 2767 = true := gap5_13_2_wo_1132_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1133_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 201 2851 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1133 : testOdd (walkStepPred 2 10 1 12820275 25626832) 201 2851 = true := gap5_13_2_wo_1133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1134_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 147 3253 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1134 : testOdd (walkStepPred 2 10 1 12820275 25626832) 147 3253 = true := gap5_13_2_wo_1134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1135_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 240 3547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1135 : testOdd (walkStepPred 2 10 1 12820275 25626832) 240 3547 = true := gap5_13_2_wo_1135_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1136_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 332 4027 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1136 : testOdd (walkStepPred 2 10 1 12820275 25626832) 332 4027 = true := gap5_13_2_wo_1136_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1137_pl : PLift (testOdd (walkStepPred 2 10 1 12820275 25626832) 460 4691 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1137 : testOdd (walkStepPred 2 10 1 12820275 25626832) 460 4691 = true := gap5_13_2_wo_1137_pl.down

theorem gap5_13_2_wc_1138 : testOdd (walkStepPred 2 10 1 12820275 25626832) 33 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_1030 gap5_13_2_wo_1031

theorem gap5_13_2_wc_1139 : testOdd (walkStepPred 2 10 1 12820275 25626832) 41 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1138 gap5_13_2_wo_1083

theorem gap5_13_2_wc_1140 : testOdd (walkStepPred 2 10 1 12820275 25626832) 42 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1139 gap5_13_2_wo_1084

theorem gap5_13_2_wc_1141 : testOdd (walkStepPred 2 10 1 12820275 25626832) 191 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1140 gap5_13_2_wo_1126

theorem gap5_13_2_wc_1142 : testOdd (walkStepPred 2 10 1 12820275 25626832) 221 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1141 gap5_13_2_wo_1127

theorem gap5_13_2_wc_1143 : testOdd (walkStepPred 2 10 1 12820275 25626832) 254 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1142 gap5_13_2_wo_1128

theorem gap5_13_2_wc_1144 : testOdd (walkStepPred 2 10 1 12820275 25626832) 299 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1143 gap5_13_2_wo_1129

theorem gap5_13_2_wc_1145 : testOdd (walkStepPred 2 10 1 12820275 25626832) 317 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1144 gap5_13_2_wo_1130

theorem gap5_13_2_wc_1146 : testOdd (walkStepPred 2 10 1 12820275 25626832) 449 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1145 gap5_13_2_wo_1131

theorem gap5_13_2_wc_1147 : testOdd (walkStepPred 2 10 1 12820275 25626832) 491 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1146 gap5_13_2_wo_1132

theorem gap5_13_2_wc_1148 : testOdd (walkStepPred 2 10 1 12820275 25626832) 692 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1147 gap5_13_2_wo_1133

theorem gap5_13_2_wc_1149 : testOdd (walkStepPred 2 10 1 12820275 25626832) 839 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1148 gap5_13_2_wo_1134

theorem gap5_13_2_wc_1150 : testOdd (walkStepPred 2 10 1 12820275 25626832) 1079 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1149 gap5_13_2_wo_1135

theorem gap5_13_2_wc_1151 : testOdd (walkStepPred 2 10 1 12820275 25626832) 1411 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1150 gap5_13_2_wo_1136

theorem gap5_13_2_wc_1152 : testOdd (walkStepPred 2 10 1 12820275 25626832) 1871 1869 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1151 gap5_13_2_wo_1137

theorem gap5_13_2_wk_1029 : walk 2 11 1 (487+2) 12820275 25626832 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_1152

theorem gap5_13_2_wh1_1028 : (Nat.ble ((10^21-1)/487+1) 12820275 || walk 2 11 1 (487+2) 12820275 25626832) = true := or_right_true gap5_13_2_wk_1029

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_1153_pl : PLift (powLoop 487 ((10^21-1)/487+1) (walk 2 11 1 (487+2)) 29 12820275 25626832 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_1153 : powLoop 487 ((10^21-1)/487+1) (walk 2 11 1 (487+2)) 29 12820275 25626832 52514 = true := gap5_13_2_wh2_1153_pl.down

theorem gap5_13_2_wp487_1027 : powLoop 487 ((10^21-1)/487+1) (walk 2 11 1 (487+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_1028 gap5_13_2_wh2_1153

theorem gap5_13_2_wo_1026 : testOdd (walkStepPred 2 11 2 26325 52514) 1 487 = true := testOdd_one (or_right_true gap5_13_2_wp487_1027)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_1154_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 489 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_1154 : testOdd (walkStepPred 2 11 2 26325 52514) 11 489 = true := gap5_13_2_wo_1154_pl.down

theorem gap5_13_2_wc_1155 : testOdd (walkStepPred 2 11 2 26325 52514) 2 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_6 gap5_13_2_wo_7

theorem gap5_13_2_wc_1156 : testOdd (walkStepPred 2 11 2 26325 52514) 5 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1155 gap5_13_2_wo_81

theorem gap5_13_2_wc_1157 : testOdd (walkStepPred 2 11 2 26325 52514) 6 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1156 gap5_13_2_wo_82

theorem gap5_13_2_wc_1158 : testOdd (walkStepPred 2 11 2 26325 52514) 17 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1157 gap5_13_2_wo_172

theorem gap5_13_2_wc_1159 : testOdd (walkStepPred 2 11 2 26325 52514) 18 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1158 gap5_13_2_wo_173

theorem gap5_13_2_wc_1160 : testOdd (walkStepPred 2 11 2 26325 52514) 23 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1159 gap5_13_2_wo_283

theorem gap5_13_2_wc_1161 : testOdd (walkStepPred 2 11 2 26325 52514) 24 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1160 gap5_13_2_wo_284

theorem gap5_13_2_wc_1162 : testOdd (walkStepPred 2 11 2 26325 52514) 35 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1161 gap5_13_2_wo_467

theorem gap5_13_2_wc_1163 : testOdd (walkStepPred 2 11 2 26325 52514) 36 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1162 gap5_13_2_wo_468

theorem gap5_13_2_wc_1164 : testOdd (walkStepPred 2 11 2 26325 52514) 38 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1163 gap5_13_2_wo_762

theorem gap5_13_2_wc_1165 : testOdd (walkStepPred 2 11 2 26325 52514) 39 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1164 gap5_13_2_wo_763

theorem gap5_13_2_wc_1166 : testOdd (walkStepPred 2 11 2 26325 52514) 50 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1165 gap5_13_2_wo_1025

theorem gap5_13_2_wc_1167 : testOdd (walkStepPred 2 11 2 26325 52514) 51 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1166 gap5_13_2_wo_1026

theorem gap5_13_2_wc_1168 : testOdd (walkStepPred 2 11 2 26325 52514) 62 387 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_1167 gap5_13_2_wo_1154

theorem gap5_13_2_w12_5 : walkCap 510 2 12 2 (case5_13.q+2) 26325 52514 = true := walkCap_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_1168

theorem gap5_13_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 26325 || (gapBody case5_13 2) 26325 52514) = true := or_right_true (or_right_true gap5_13_2_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_GL1h2_1169_pl : PLift (powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 29 26325 52514 3751 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_GL1h2_1169 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 29 26325 52514 3751 = true := gap5_13_2_GL1h2_1169_pl.down

theorem gap5_13_2_GL1_3 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 30 2025 3751 3751 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_GL1h1_4 gap5_13_2_GL1h2_1169

theorem gap5_13_2_GL0h1_2 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 2025 || (gapQ case5_13 2) 2025 3751) = true := or_right_true gap5_13_2_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_GL0h2_1170_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 28 2025 3751 121 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_GL0h2_1170 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 28 2025 3751 121 = true := gap5_13_2_GL0h2_1170_pl.down

theorem gap5_13_2_gtop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 29 405 726 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_GL0h1_2 gap5_13_2_GL0h2_1170

theorem gap5_13_2 : scanGap case5_13 2 = true := gap5_13_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_7_gtop_1_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 7) 29 405 726 121 = true) := ⟨by decide +kernel⟩
theorem gap5_13_7_gtop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 7) 29 405 726 121 = true := gap5_13_7_gtop_1_pl.down

theorem gap5_13_7 : scanGap case5_13 7 = true := gap5_13_7_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_11_gtop_1_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 11) 29 405 726 121 = true) := ⟨by decide +kernel⟩
theorem gap5_13_11_gtop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 11) 29 405 726 121 = true := gap5_13_11_gtop_1_pl.down

theorem gap5_13_11 : scanGap case5_13 11 = true := gap5_13_11_gtop_1

theorem scan5_13 : ScanOK case5_13 := ⟨boot5_13, fun z hz => by
  simp only [case5_13, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact gap5_13_2
  · exact gap5_13_7
  · exact gap5_13_11
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed5_13, scan5_13⟩, by simp⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro b q exp3 h5b hn7b hn11b h13b h25b hsm hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 h5b hn7b hn11b h13b h25b hsm bound odd abundant primitive card)
