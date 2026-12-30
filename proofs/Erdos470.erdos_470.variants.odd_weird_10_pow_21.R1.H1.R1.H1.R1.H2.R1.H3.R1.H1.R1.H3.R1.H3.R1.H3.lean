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
      bootstrap (caseMinM C) (caseMult C) 8 510 m s) 29 405 726 121

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q^2+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walkCap 660 z 12 2 510 m s) 29 405 726 121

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
  bootstrap (caseMinM C) (caseMult C) 8 510 m s

def bootQ (C : Case) (m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/(C.q^2)+1) m s (bootBody C)

def gapBody (_C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walkCap 660 z 12 2 510 m s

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
    bootstrap (caseMinM C) (caseMult C) 8 510 m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walkCap 660 z 12 2 510 m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^4*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ok1' : powLoop C.p ((10^21-1)/C.q^2+1) (fun m s => powers C.q ((10^21-1)/C.q^2+1) m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 510 m s) 29 (3^4 * C.p) (powerSum 3 4 * C.p + powerSum 3 4) (powerSum 3 4) = true := by
    have h0 := ok.1; unfold scanBoot at h0; rw [hp5] at h0 ⊢
    simpa [show (3^4 * 5 : ℕ) = 405 by decide, show powerSum 3 4 * 5 + powerSum 3 4 = 726 by decide, show powerSum 3 4 = 121 by decide] using h0
  have b₁ := powers2_sound pl hi2 (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok1'
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have ok2' : powLoop C.p ((10^21-1)/C.q^2+1) (fun m s => powers C.q ((10^21-1)/C.q^2+1) m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walkCap 660 z 12 2 510 m s) 29 (3^4 * C.p) (powerSum 3 4 * C.p + powerSum 3 4) (powerSum 3 4) = true := by
    have h0 := ok.2 z hz; unfold scanGap at h0; rw [hp5] at h0 ⊢
    simpa [show (3^4 * 5 : ℕ) = 405 by decide, show powerSum 3 4 * 5 + powerSum 3 4 = 726 by decide, show powerSum 3 4 = 121 by decide] using h0
  have g₁ := powers2_sound pl hi2 (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok2'
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (hp5 : C.p = 5) (hq13 : C.q = 13) (hi2 : 2 ≤ i) (ip : 0 < i) (jp : 0 < j) (ht_lt : t < 660)
    (fit : TailFits 510 ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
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
  have invLo : Prefix 510 m s := ⟨inv.1, fun p hp hd => lt_of_lt_of_le (inv.2 p hp hd) (by omega)⟩
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp invLo (by omega) fit lu enough (fun _ => boot) lt ab prim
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
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hq_eq : q = 13) (hi2 : 2 ≤ i) (ht_ge : 510 ≤ t) (ht_lt : t < 660) (rep : LastSingle ((t,e)::xs))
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
  have tlLo : TailFits 510 ((t,e)::xs) := ⟨ht_ge, tl.2⟩
  have r := apply_case hm hc pp qp pq (by simp [casesList] at mem; rw [mem]; rfl) (by simp [casesList] at mem; rw [mem]; rfl) hi2 ip jp ht_lt tlLo rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 4) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (h13b : 13 ∣ b) (h25b : 25 ∣ b) (hbg : ∀ r ∈ b.primeFactors, 13 < r → 510 ≤ r) (hsm : ∃ r ∈ b.primeFactors, 13 < r ∧ r < 660)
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
  have ht_ge : 510 ≤ t := by
    have htmem : (t, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have htpr : t.Prime := (primeCoordinates_prime_pos htmem).1
    have htdvd : t ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp htmem).1
    have hys_ne : ys ≠ [] := by
      intro hy; subst hy; simp at len
    obtain ⟨w, ys', rfl⟩ := List.exists_cons_of_ne_nil hys_ne
    have htw : t < w.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).1 w List.mem_cons_self
    have hwq : w.1 ≤ q := xmax w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have htb : t ∣ b := by
      rcases htpr.dvd_mul.mp htdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq htpr hq).mp h; omega
    exact hbg t (Nat.mem_primeFactors.mpr ⟨htpr, htb, bp⟩) (by omega)
  have ht_lt : t < 660 := by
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
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq hi2 ht_ge ht_lt single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed5_13_pl : PLift (Seeded case5_13) := ⟨
  start (g:=11) (k:=61) (n:=1494) (last:=27)
    (L:=[1, 3, 5, 9, 13, 15, 27]) (D:=[39, 45, 65, 81, 117, 135, 195, 351, 405]) (by decide +kernel)⟩
theorem seed5_13 : Seeded case5_13 := seed5_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_6_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 23 511 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_6 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 23 511 = true := boot5_13_bo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_7_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 15 557 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_7 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 15 557 = true := boot5_13_bo_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_8_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 15 587 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_8 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 15 587 = true := boot5_13_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_9_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 19 617 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_9 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 19 617 = true := boot5_13_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_10_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 23 655 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_10 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 23 655 = true := boot5_13_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_11_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 21 701 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_11 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 21 701 = true := boot5_13_bo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_12_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 22 743 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_12 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 22 743 = true := boot5_13_bo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_13_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 21 787 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_13 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 21 787 = true := boot5_13_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_14_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 829 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_14 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 829 = true := boot5_13_bo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 35 883 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_15 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 35 883 = true := boot5_13_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 34 953 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_16 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 34 953 = true := boot5_13_bo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_17_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 36 1021 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_17 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 36 1021 = true := boot5_13_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_18_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 50 1093 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_18 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 50 1093 = true := boot5_13_bo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_19_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 54 1193 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_19 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 54 1193 = true := boot5_13_bo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_20_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 79 1301 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_20 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 79 1301 = true := boot5_13_bo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_21_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 117 1459 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_21 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 117 1459 = true := boot5_13_bo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_22_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 124 1693 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_22 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 124 1693 = true := boot5_13_bo_22_pl.down

theorem boot5_13_bc_23 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 38 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_6 boot5_13_bo_7

theorem boot5_13_bc_24 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 53 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_23 boot5_13_bo_8

theorem boot5_13_bc_25 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 72 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_24 boot5_13_bo_9

theorem boot5_13_bc_26 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 95 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_25 boot5_13_bo_10

theorem boot5_13_bc_27 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 116 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_26 boot5_13_bo_11

theorem boot5_13_bc_28 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 138 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_27 boot5_13_bo_12

theorem boot5_13_bc_29 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 159 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_28 boot5_13_bo_13

theorem boot5_13_bc_30 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 186 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_29 boot5_13_bo_14

theorem boot5_13_bc_31 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 221 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_30 boot5_13_bo_15

theorem boot5_13_bc_32 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 255 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_31 boot5_13_bo_16

theorem boot5_13_bc_33 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 291 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_32 boot5_13_bo_17

theorem boot5_13_bc_34 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 341 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_33 boot5_13_bo_18

theorem boot5_13_bc_35 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 395 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_34 boot5_13_bo_19

theorem boot5_13_bc_36 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 474 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_35 boot5_13_bo_20

theorem boot5_13_bc_37 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 591 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_36 boot5_13_bo_21

theorem boot5_13_bc_38 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 715 511 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_37 boot5_13_bo_22

theorem boot5_13_b8_5 : bootstrap (caseMinM case5_13) (caseMult case5_13) 8 510 26325 52514 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_38

theorem boot5_13_BL1h1_4 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 26325 || (bootBody case5_13) 26325 52514) = true := or_right_true boot5_13_b8_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_BL1h2_39_pl : PLift (powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 29 26325 52514 3751 = true) := ⟨by decide +kernel⟩
theorem boot5_13_BL1h2_39 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 29 26325 52514 3751 = true := boot5_13_BL1h2_39_pl.down

theorem boot5_13_BL1_3 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 30 2025 3751 3751 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_BL1h1_4 boot5_13_BL1h2_39

theorem boot5_13_BL0h1_2 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 2025 || (bootQ case5_13) 2025 3751) = true := or_right_true boot5_13_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_BL0h2_40_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 28 2025 3751 121 = true) := ⟨by decide +kernel⟩
theorem boot5_13_BL0h2_40 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 28 2025 3751 121 = true := boot5_13_BL0h2_40_pl.down

theorem boot5_13_btop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 29 405 726 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_BL0h1_2 boot5_13_BL0h2_40

theorem boot5_13 : scanBoot case5_13 = true := boot5_13_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_6_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 6 511 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_6 : testOdd (walkStepPred 2 11 2 26325 52514) 6 511 = true := gap5_13_2_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_11_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 59 1479 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_11 : testOdd (walkStepPred 2 10 1 13767975 27517336) 59 1479 = true := gap5_13_2_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_16_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 19905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_16 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 19905 = true := gap5_13_2_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_17_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 22305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_17 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 22305 = true := gap5_13_2_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_18_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 24705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_18 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 24705 = true := gap5_13_2_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_19_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 27105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_19 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 27105 = true := gap5_13_2_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_20_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 29505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_20 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 29505 = true := gap5_13_2_wo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_21_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 31905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_21 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 31905 = true := gap5_13_2_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_22_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 34305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_22 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 34305 = true := gap5_13_2_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_23_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 36705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_23 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 1200 36705 = true := gap5_13_2_wo_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_24_pl : PLift (testOdd (walkStepPred 2 9 0 21987456075 43972702928) 354 39105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_24 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 354 39105 = true := gap5_13_2_wo_24_pl.down

theorem gap5_13_2_wc_25 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 2400 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_16 gap5_13_2_wo_17

theorem gap5_13_2_wc_26 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 3600 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_25 gap5_13_2_wo_18

theorem gap5_13_2_wc_27 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 4800 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_26 gap5_13_2_wo_19

theorem gap5_13_2_wc_28 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 6000 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_27 gap5_13_2_wo_20

theorem gap5_13_2_wc_29 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 7200 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_28 gap5_13_2_wo_21

theorem gap5_13_2_wc_30 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 8400 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_29 gap5_13_2_wo_22

theorem gap5_13_2_wc_31 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 9600 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_30 gap5_13_2_wo_23

theorem gap5_13_2_wc_32 : testOdd (walkStepPred 2 9 0 21987456075 43972702928) 9954 19905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_31 gap5_13_2_wo_24

theorem gap5_13_2_wk_15 : walk 2 10 0 (1597+2) 21987456075 43972702928 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_32

theorem gap5_13_2_wh1_14 : (Nat.ble ((10^21-1)/1597+1) 21987456075 || walk 2 10 0 (1597+2) 21987456075 43972702928) = true := or_right_true gap5_13_2_wk_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_33_pl : PLift (powLoop 1597 ((10^21-1)/1597+1) (walk 2 10 0 (1597+2)) 29 21987456075 43972702928 27517336 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_33 : powLoop 1597 ((10^21-1)/1597+1) (walk 2 10 0 (1597+2)) 29 21987456075 43972702928 27517336 = true := gap5_13_2_wh2_33_pl.down

theorem gap5_13_2_wp1597_13 : powLoop 1597 ((10^21-1)/1597+1) (walk 2 10 0 (1597+2)) 30 13767975 27517336 27517336 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_14 gap5_13_2_wh2_33

theorem gap5_13_2_wo_12 : testOdd (walkStepPred 2 10 1 13767975 27517336) 1 1597 = true := testOdd_one (or_right_true gap5_13_2_wp1597_13)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_34_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 14 1599 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_34 : testOdd (walkStepPred 2 10 1 13767975 27517336) 14 1599 = true := gap5_13_2_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_35_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 15 1627 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_35 : testOdd (walkStepPred 2 10 1 13767975 27517336) 15 1627 = true := gap5_13_2_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_36_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 45 1657 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_36 : testOdd (walkStepPred 2 10 1 13767975 27517336) 45 1657 = true := gap5_13_2_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_37_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 18 1747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_37 : testOdd (walkStepPred 2 10 1 13767975 27517336) 18 1747 = true := gap5_13_2_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_38_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 24 1783 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_38 : testOdd (walkStepPred 2 10 1 13767975 27517336) 24 1783 = true := gap5_13_2_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_39_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 60 1831 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_39 : testOdd (walkStepPred 2 10 1 13767975 27517336) 60 1831 = true := gap5_13_2_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_40_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 30 1951 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_40 : testOdd (walkStepPred 2 10 1 13767975 27517336) 30 1951 = true := gap5_13_2_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_41_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 120 2011 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_41 : testOdd (walkStepPred 2 10 1 13767975 27517336) 120 2011 = true := gap5_13_2_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_42_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 153 2251 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_42 : testOdd (walkStepPred 2 10 1 13767975 27517336) 153 2251 = true := gap5_13_2_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_43_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 312 2557 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_43 : testOdd (walkStepPred 2 10 1 13767975 27517336) 312 2557 = true := gap5_13_2_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_44_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 561 3181 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_44 : testOdd (walkStepPred 2 10 1 13767975 27517336) 561 3181 = true := gap5_13_2_wo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_45_pl : PLift (testOdd (walkStepPred 2 10 1 13767975 27517336) 69 4303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_45 : testOdd (walkStepPred 2 10 1 13767975 27517336) 69 4303 = true := gap5_13_2_wo_45_pl.down

theorem gap5_13_2_wc_46 : testOdd (walkStepPred 2 10 1 13767975 27517336) 60 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_11 gap5_13_2_wo_12

theorem gap5_13_2_wc_47 : testOdd (walkStepPred 2 10 1 13767975 27517336) 74 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_46 gap5_13_2_wo_34

theorem gap5_13_2_wc_48 : testOdd (walkStepPred 2 10 1 13767975 27517336) 89 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_47 gap5_13_2_wo_35

theorem gap5_13_2_wc_49 : testOdd (walkStepPred 2 10 1 13767975 27517336) 134 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_48 gap5_13_2_wo_36

theorem gap5_13_2_wc_50 : testOdd (walkStepPred 2 10 1 13767975 27517336) 152 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_49 gap5_13_2_wo_37

theorem gap5_13_2_wc_51 : testOdd (walkStepPred 2 10 1 13767975 27517336) 176 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_50 gap5_13_2_wo_38

theorem gap5_13_2_wc_52 : testOdd (walkStepPred 2 10 1 13767975 27517336) 236 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_51 gap5_13_2_wo_39

theorem gap5_13_2_wc_53 : testOdd (walkStepPred 2 10 1 13767975 27517336) 266 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_52 gap5_13_2_wo_40

theorem gap5_13_2_wc_54 : testOdd (walkStepPred 2 10 1 13767975 27517336) 386 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_53 gap5_13_2_wo_41

theorem gap5_13_2_wc_55 : testOdd (walkStepPred 2 10 1 13767975 27517336) 539 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_54 gap5_13_2_wo_42

theorem gap5_13_2_wc_56 : testOdd (walkStepPred 2 10 1 13767975 27517336) 851 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_55 gap5_13_2_wo_43

theorem gap5_13_2_wc_57 : testOdd (walkStepPred 2 10 1 13767975 27517336) 1412 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_56 gap5_13_2_wo_44

theorem gap5_13_2_wc_58 : testOdd (walkStepPred 2 10 1 13767975 27517336) 1481 1479 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_57 gap5_13_2_wo_45

theorem gap5_13_2_wk_10 : walk 2 11 1 (523+2) 13767975 27517336 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_58

theorem gap5_13_2_wh1_9 : (Nat.ble ((10^21-1)/523+1) 13767975 || walk 2 11 1 (523+2) 13767975 27517336) = true := or_right_true gap5_13_2_wk_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_59_pl : PLift (powLoop 523 ((10^21-1)/523+1) (walk 2 11 1 (523+2)) 29 13767975 27517336 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_59 : powLoop 523 ((10^21-1)/523+1) (walk 2 11 1 (523+2)) 29 13767975 27517336 52514 = true := gap5_13_2_wh2_59_pl.down

theorem gap5_13_2_wp523_8 : powLoop 523 ((10^21-1)/523+1) (walk 2 11 1 (523+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_9 gap5_13_2_wh2_59

theorem gap5_13_2_wo_7 : testOdd (walkStepPred 2 11 2 26325 52514) 1 523 = true := testOdd_one (or_right_true gap5_13_2_wp523_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_60_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 8 525 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_60 : testOdd (walkStepPred 2 11 2 26325 52514) 8 525 = true := gap5_13_2_wo_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_65_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 14 1353 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_65 : testOdd (walkStepPred 2 10 1 14241825 28462588) 14 1353 = true := gap5_13_2_wo_65_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_70_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 63035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_70 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 63035 = true := gap5_13_2_wo_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_71_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 65435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_71 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 65435 = true := gap5_13_2_wo_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_72_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 67835 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_72 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 67835 = true := gap5_13_2_wo_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_73_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 70235 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_73 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 70235 = true := gap5_13_2_wo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_74_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 72635 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_74 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 72635 = true := gap5_13_2_wo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_75_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 75035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_75 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 75035 = true := gap5_13_2_wo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_76_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 77435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_76 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 77435 = true := gap5_13_2_wo_76_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_77_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 79835 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_77 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 79835 = true := gap5_13_2_wo_77_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_78_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 82235 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_78 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 82235 = true := gap5_13_2_wo_78_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_79_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 84635 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_79 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 84635 = true := gap5_13_2_wo_79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_80_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 87035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_80 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 87035 = true := gap5_13_2_wo_80_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_81_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 89435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_81 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 89435 = true := gap5_13_2_wo_81_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_82_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 91835 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_82 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 91835 = true := gap5_13_2_wo_82_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_83_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 94235 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_83 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 94235 = true := gap5_13_2_wo_83_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_84_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 96635 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_84 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 96635 = true := gap5_13_2_wo_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_85_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 99035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_85 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 99035 = true := gap5_13_2_wo_85_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_86_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 101435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_86 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 101435 = true := gap5_13_2_wo_86_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_87_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 103835 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_87 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 103835 = true := gap5_13_2_wo_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_88_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 106235 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_88 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 106235 = true := gap5_13_2_wo_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_89_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 108635 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_89 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 108635 = true := gap5_13_2_wo_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_90_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 111035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_90 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 111035 = true := gap5_13_2_wo_90_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_91_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 113435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_91 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 113435 = true := gap5_13_2_wo_91_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_92_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 115835 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_92 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 115835 = true := gap5_13_2_wo_92_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_93_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 118235 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_93 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 118235 = true := gap5_13_2_wo_93_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_94_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 120635 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_94 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 120635 = true := gap5_13_2_wo_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_95_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 123035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_95 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 1200 123035 = true := gap5_13_2_wo_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_96_pl : PLift (testOdd (walkStepPred 2 9 0 19667960325 39335296616) 318 125435 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_96 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 318 125435 = true := gap5_13_2_wo_96_pl.down

theorem gap5_13_2_wc_97 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 2400 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_70 gap5_13_2_wo_71

theorem gap5_13_2_wc_98 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 3600 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_97 gap5_13_2_wo_72

theorem gap5_13_2_wc_99 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 4800 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_98 gap5_13_2_wo_73

theorem gap5_13_2_wc_100 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 6000 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_99 gap5_13_2_wo_74

theorem gap5_13_2_wc_101 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 7200 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_100 gap5_13_2_wo_75

theorem gap5_13_2_wc_102 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 8400 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_101 gap5_13_2_wo_76

theorem gap5_13_2_wc_103 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 9600 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_102 gap5_13_2_wo_77

theorem gap5_13_2_wc_104 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 10800 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_103 gap5_13_2_wo_78

theorem gap5_13_2_wc_105 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 12000 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_104 gap5_13_2_wo_79

theorem gap5_13_2_wc_106 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 13200 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_105 gap5_13_2_wo_80

theorem gap5_13_2_wc_107 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 14400 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_106 gap5_13_2_wo_81

theorem gap5_13_2_wc_108 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 15600 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_107 gap5_13_2_wo_82

theorem gap5_13_2_wc_109 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 16800 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_108 gap5_13_2_wo_83

theorem gap5_13_2_wc_110 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 18000 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_109 gap5_13_2_wo_84

theorem gap5_13_2_wc_111 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 19200 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_110 gap5_13_2_wo_85

theorem gap5_13_2_wc_112 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 20400 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_111 gap5_13_2_wo_86

theorem gap5_13_2_wc_113 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 21600 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_112 gap5_13_2_wo_87

theorem gap5_13_2_wc_114 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 22800 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_113 gap5_13_2_wo_88

theorem gap5_13_2_wc_115 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 24000 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_114 gap5_13_2_wo_89

theorem gap5_13_2_wc_116 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 25200 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_115 gap5_13_2_wo_90

theorem gap5_13_2_wc_117 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 26400 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_116 gap5_13_2_wo_91

theorem gap5_13_2_wc_118 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 27600 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_117 gap5_13_2_wo_92

theorem gap5_13_2_wc_119 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 28800 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_118 gap5_13_2_wo_93

theorem gap5_13_2_wc_120 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 30000 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_119 gap5_13_2_wo_94

theorem gap5_13_2_wc_121 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 31200 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_120 gap5_13_2_wo_95

theorem gap5_13_2_wc_122 : testOdd (walkStepPred 2 9 0 19667960325 39335296616) 31518 63035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_121 gap5_13_2_wo_96

theorem gap5_13_2_wk_69 : walk 2 10 0 (1381+2) 19667960325 39335296616 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_122

theorem gap5_13_2_wh1_68 : (Nat.ble ((10^21-1)/1381+1) 19667960325 || walk 2 10 0 (1381+2) 19667960325 39335296616) = true := or_right_true gap5_13_2_wk_69

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_123_pl : PLift (powLoop 1381 ((10^21-1)/1381+1) (walk 2 10 0 (1381+2)) 29 19667960325 39335296616 28462588 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_123 : powLoop 1381 ((10^21-1)/1381+1) (walk 2 10 0 (1381+2)) 29 19667960325 39335296616 28462588 = true := gap5_13_2_wh2_123_pl.down

theorem gap5_13_2_wp1381_67 : powLoop 1381 ((10^21-1)/1381+1) (walk 2 10 0 (1381+2)) 30 14241825 28462588 28462588 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_68 gap5_13_2_wh2_123

theorem gap5_13_2_wo_66 : testOdd (walkStepPred 2 10 1 14241825 28462588) 1 1381 = true := testOdd_one (or_right_true gap5_13_2_wp1381_67)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_124_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 92 1383 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_124 : testOdd (walkStepPred 2 10 1 14241825 28462588) 92 1383 = true := gap5_13_2_wo_124_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_125_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 27 1567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_125 : testOdd (walkStepPred 2 10 1 14241825 28462588) 27 1567 = true := gap5_13_2_wo_125_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_126_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 51 1621 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_126 : testOdd (walkStepPred 2 10 1 14241825 28462588) 51 1621 = true := gap5_13_2_wo_126_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_127_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 54 1723 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_127 : testOdd (walkStepPred 2 10 1 14241825 28462588) 54 1723 = true := gap5_13_2_wo_127_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_128_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 60 1831 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_128 : testOdd (walkStepPred 2 10 1 14241825 28462588) 60 1831 = true := gap5_13_2_wo_128_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_129_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 195 1951 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_129 : testOdd (walkStepPred 2 10 1 14241825 28462588) 195 1951 = true := gap5_13_2_wo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_130_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 231 2341 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_130 : testOdd (walkStepPred 2 10 1 14241825 28462588) 231 2341 = true := gap5_13_2_wo_130_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_131_pl : PLift (testOdd (walkStepPred 2 10 1 14241825 28462588) 628 2803 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_131 : testOdd (walkStepPred 2 10 1 14241825 28462588) 628 2803 = true := gap5_13_2_wo_131_pl.down

theorem gap5_13_2_wc_132 : testOdd (walkStepPred 2 10 1 14241825 28462588) 15 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_65 gap5_13_2_wo_66

theorem gap5_13_2_wc_133 : testOdd (walkStepPred 2 10 1 14241825 28462588) 107 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_132 gap5_13_2_wo_124

theorem gap5_13_2_wc_134 : testOdd (walkStepPred 2 10 1 14241825 28462588) 134 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_133 gap5_13_2_wo_125

theorem gap5_13_2_wc_135 : testOdd (walkStepPred 2 10 1 14241825 28462588) 185 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_134 gap5_13_2_wo_126

theorem gap5_13_2_wc_136 : testOdd (walkStepPred 2 10 1 14241825 28462588) 239 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_135 gap5_13_2_wo_127

theorem gap5_13_2_wc_137 : testOdd (walkStepPred 2 10 1 14241825 28462588) 299 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_136 gap5_13_2_wo_128

theorem gap5_13_2_wc_138 : testOdd (walkStepPred 2 10 1 14241825 28462588) 494 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_137 gap5_13_2_wo_129

theorem gap5_13_2_wc_139 : testOdd (walkStepPred 2 10 1 14241825 28462588) 725 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_138 gap5_13_2_wo_130

theorem gap5_13_2_wc_140 : testOdd (walkStepPred 2 10 1 14241825 28462588) 1353 1353 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_139 gap5_13_2_wo_131

theorem gap5_13_2_wk_64 : walk 2 11 1 (541+2) 14241825 28462588 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_140

theorem gap5_13_2_wh1_63 : (Nat.ble ((10^21-1)/541+1) 14241825 || walk 2 11 1 (541+2) 14241825 28462588) = true := or_right_true gap5_13_2_wk_64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_141_pl : PLift (powLoop 541 ((10^21-1)/541+1) (walk 2 11 1 (541+2)) 29 14241825 28462588 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_141 : powLoop 541 ((10^21-1)/541+1) (walk 2 11 1 (541+2)) 29 14241825 28462588 52514 = true := gap5_13_2_wh2_141_pl.down

theorem gap5_13_2_wp541_62 : powLoop 541 ((10^21-1)/541+1) (walk 2 11 1 (541+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_63 gap5_13_2_wh2_141

theorem gap5_13_2_wo_61 : testOdd (walkStepPred 2 11 2 26325 52514) 1 541 = true := testOdd_one (or_right_true gap5_13_2_wp541_62)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_142_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 543 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_142 : testOdd (walkStepPred 2 11 2 26325 52514) 2 543 = true := gap5_13_2_wo_142_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_147_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 32 1317 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_147 : testOdd (walkStepPred 2 10 1 14399775 28777672) 32 1317 = true := gap5_13_2_wo_147_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_152_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 27699 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_152 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 27699 = true := gap5_13_2_wo_152_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_153_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 30099 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_153 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 30099 = true := gap5_13_2_wo_153_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_154_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 32499 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_154 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 32499 = true := gap5_13_2_wo_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_155_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 34899 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_155 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 34899 = true := gap5_13_2_wo_155_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_156_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 37299 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_156 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 37299 = true := gap5_13_2_wo_156_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_157_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 39699 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_157 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 39699 = true := gap5_13_2_wo_157_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_158_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 42099 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_158 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 42099 = true := gap5_13_2_wo_158_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_159_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 44499 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_159 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 44499 = true := gap5_13_2_wo_159_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_160_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 46899 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_160 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 46899 = true := gap5_13_2_wo_160_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_161_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 49299 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_161 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 49299 = true := gap5_13_2_wo_161_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_162_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 51699 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_162 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 1200 51699 = true := gap5_13_2_wo_162_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_163_pl : PLift (testOdd (walkStepPred 2 9 0 19886089275 39770742704) 651 54099 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_163 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 651 54099 = true := gap5_13_2_wo_163_pl.down

theorem gap5_13_2_wc_164 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 2400 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_152 gap5_13_2_wo_153

theorem gap5_13_2_wc_165 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 3600 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_164 gap5_13_2_wo_154

theorem gap5_13_2_wc_166 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 4800 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_165 gap5_13_2_wo_155

theorem gap5_13_2_wc_167 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 6000 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_166 gap5_13_2_wo_156

theorem gap5_13_2_wc_168 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 7200 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_167 gap5_13_2_wo_157

theorem gap5_13_2_wc_169 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 8400 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_168 gap5_13_2_wo_158

theorem gap5_13_2_wc_170 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 9600 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_169 gap5_13_2_wo_159

theorem gap5_13_2_wc_171 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 10800 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_170 gap5_13_2_wo_160

theorem gap5_13_2_wc_172 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 12000 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_171 gap5_13_2_wo_161

theorem gap5_13_2_wc_173 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 13200 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_172 gap5_13_2_wo_162

theorem gap5_13_2_wc_174 : testOdd (walkStepPred 2 9 0 19886089275 39770742704) 13851 27699 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_173 gap5_13_2_wo_163

theorem gap5_13_2_wk_151 : walk 2 10 0 (1381+2) 19886089275 39770742704 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_174

theorem gap5_13_2_wh1_150 : (Nat.ble ((10^21-1)/1381+1) 19886089275 || walk 2 10 0 (1381+2) 19886089275 39770742704) = true := or_right_true gap5_13_2_wk_151

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_175_pl : PLift (powLoop 1381 ((10^21-1)/1381+1) (walk 2 10 0 (1381+2)) 29 19886089275 39770742704 28777672 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_175 : powLoop 1381 ((10^21-1)/1381+1) (walk 2 10 0 (1381+2)) 29 19886089275 39770742704 28777672 = true := gap5_13_2_wh2_175_pl.down

theorem gap5_13_2_wp1381_149 : powLoop 1381 ((10^21-1)/1381+1) (walk 2 10 0 (1381+2)) 30 14399775 28777672 28777672 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_150 gap5_13_2_wh2_175

theorem gap5_13_2_wo_148 : testOdd (walkStepPred 2 10 1 14399775 28777672) 1 1381 = true := testOdd_one (or_right_true gap5_13_2_wp1381_149)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_176_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 50 1383 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_176 : testOdd (walkStepPred 2 10 1 14399775 28777672) 50 1383 = true := gap5_13_2_wo_176_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_177_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 42 1483 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_177 : testOdd (walkStepPred 2 10 1 14399775 28777672) 42 1483 = true := gap5_13_2_wo_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_178_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 63 1567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_178 : testOdd (walkStepPred 2 10 1 14399775 28777672) 63 1567 = true := gap5_13_2_wo_178_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_179_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 90 1693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_179 : testOdd (walkStepPred 2 10 1 14399775 28777672) 90 1693 = true := gap5_13_2_wo_179_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_180_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 249 1873 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_180 : testOdd (walkStepPred 2 10 1 14399775 28777672) 249 1873 = true := gap5_13_2_wo_180_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_181_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 168 2371 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_181 : testOdd (walkStepPred 2 10 1 14399775 28777672) 168 2371 = true := gap5_13_2_wo_181_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_182_pl : PLift (testOdd (walkStepPred 2 10 1 14399775 28777672) 622 2707 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_182 : testOdd (walkStepPred 2 10 1 14399775 28777672) 622 2707 = true := gap5_13_2_wo_182_pl.down

theorem gap5_13_2_wc_183 : testOdd (walkStepPred 2 10 1 14399775 28777672) 33 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_147 gap5_13_2_wo_148

theorem gap5_13_2_wc_184 : testOdd (walkStepPred 2 10 1 14399775 28777672) 83 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_183 gap5_13_2_wo_176

theorem gap5_13_2_wc_185 : testOdd (walkStepPred 2 10 1 14399775 28777672) 125 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_184 gap5_13_2_wo_177

theorem gap5_13_2_wc_186 : testOdd (walkStepPred 2 10 1 14399775 28777672) 188 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_185 gap5_13_2_wo_178

theorem gap5_13_2_wc_187 : testOdd (walkStepPred 2 10 1 14399775 28777672) 278 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_186 gap5_13_2_wo_179

theorem gap5_13_2_wc_188 : testOdd (walkStepPred 2 10 1 14399775 28777672) 527 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_187 gap5_13_2_wo_180

theorem gap5_13_2_wc_189 : testOdd (walkStepPred 2 10 1 14399775 28777672) 695 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_188 gap5_13_2_wo_181

theorem gap5_13_2_wc_190 : testOdd (walkStepPred 2 10 1 14399775 28777672) 1317 1317 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_189 gap5_13_2_wo_182

theorem gap5_13_2_wk_146 : walk 2 11 1 (547+2) 14399775 28777672 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_190

theorem gap5_13_2_wh1_145 : (Nat.ble ((10^21-1)/547+1) 14399775 || walk 2 11 1 (547+2) 14399775 28777672) = true := or_right_true gap5_13_2_wk_146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_191_pl : PLift (powLoop 547 ((10^21-1)/547+1) (walk 2 11 1 (547+2)) 29 14399775 28777672 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_191 : powLoop 547 ((10^21-1)/547+1) (walk 2 11 1 (547+2)) 29 14399775 28777672 52514 = true := gap5_13_2_wh2_191_pl.down

theorem gap5_13_2_wp547_144 : powLoop 547 ((10^21-1)/547+1) (walk 2 11 1 (547+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_145 gap5_13_2_wh2_191

theorem gap5_13_2_wo_143 : testOdd (walkStepPred 2 11 2 26325 52514) 1 547 = true := testOdd_one (or_right_true gap5_13_2_wp547_144)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_192_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 14 549 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_192 : testOdd (walkStepPred 2 11 2 26325 52514) 14 549 = true := gap5_13_2_wo_192_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_197_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 15 1171 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_197 : testOdd (walkStepPred 2 10 1 15189525 30353092) 15 1171 = true := gap5_13_2_wo_197_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_202_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 44361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_202 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 44361 = true := gap5_13_2_wo_202_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_203_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 46761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_203 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 46761 = true := gap5_13_2_wo_203_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_204_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 49161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_204 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 49161 = true := gap5_13_2_wo_204_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_205_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 51561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_205 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 51561 = true := gap5_13_2_wo_205_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_206_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 53961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_206 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 53961 = true := gap5_13_2_wo_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_207_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 56361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_207 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 56361 = true := gap5_13_2_wo_207_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_208_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 58761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_208 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 58761 = true := gap5_13_2_wo_208_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_209_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 61161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_209 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 61161 = true := gap5_13_2_wo_209_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_210_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 63561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_210 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 63561 = true := gap5_13_2_wo_210_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_211_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 65961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_211 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 65961 = true := gap5_13_2_wo_211_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_212_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 68361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_212 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 68361 = true := gap5_13_2_wo_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_213_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 70761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_213 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 70761 = true := gap5_13_2_wo_213_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_214_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 73161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_214 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 73161 = true := gap5_13_2_wo_214_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_215_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 75561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_215 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 75561 = true := gap5_13_2_wo_215_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_216_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 77961 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_216 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 77961 = true := gap5_13_2_wo_216_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_217_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 80361 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_217 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 80361 = true := gap5_13_2_wo_217_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_218_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 82761 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_218 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 82761 = true := gap5_13_2_wo_218_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_219_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 85161 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_219 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 1200 85161 = true := gap5_13_2_wo_219_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_220_pl : PLift (testOdd (walkStepPred 2 9 0 18242619525 36484416584) 581 87561 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_220 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 581 87561 = true := gap5_13_2_wo_220_pl.down

theorem gap5_13_2_wc_221 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 2400 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_202 gap5_13_2_wo_203

theorem gap5_13_2_wc_222 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 3600 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_221 gap5_13_2_wo_204

theorem gap5_13_2_wc_223 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 4800 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_222 gap5_13_2_wo_205

theorem gap5_13_2_wc_224 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 6000 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_223 gap5_13_2_wo_206

theorem gap5_13_2_wc_225 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 7200 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_224 gap5_13_2_wo_207

theorem gap5_13_2_wc_226 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 8400 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_225 gap5_13_2_wo_208

theorem gap5_13_2_wc_227 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 9600 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_226 gap5_13_2_wo_209

theorem gap5_13_2_wc_228 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 10800 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_227 gap5_13_2_wo_210

theorem gap5_13_2_wc_229 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 12000 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_228 gap5_13_2_wo_211

theorem gap5_13_2_wc_230 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 13200 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_229 gap5_13_2_wo_212

theorem gap5_13_2_wc_231 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 14400 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_230 gap5_13_2_wo_213

theorem gap5_13_2_wc_232 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 15600 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_231 gap5_13_2_wo_214

theorem gap5_13_2_wc_233 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 16800 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_232 gap5_13_2_wo_215

theorem gap5_13_2_wc_234 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 18000 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_233 gap5_13_2_wo_216

theorem gap5_13_2_wc_235 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 19200 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_234 gap5_13_2_wo_217

theorem gap5_13_2_wc_236 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 20400 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_235 gap5_13_2_wo_218

theorem gap5_13_2_wc_237 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 21600 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_236 gap5_13_2_wo_219

theorem gap5_13_2_wc_238 : testOdd (walkStepPred 2 9 0 18242619525 36484416584) 22181 44361 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_237 gap5_13_2_wo_220

theorem gap5_13_2_wk_201 : walk 2 10 0 (1201+2) 18242619525 36484416584 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_238

theorem gap5_13_2_wh1_200 : (Nat.ble ((10^21-1)/1201+1) 18242619525 || walk 2 10 0 (1201+2) 18242619525 36484416584) = true := or_right_true gap5_13_2_wk_201

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_239_pl : PLift (powLoop 1201 ((10^21-1)/1201+1) (walk 2 10 0 (1201+2)) 29 18242619525 36484416584 30353092 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_239 : powLoop 1201 ((10^21-1)/1201+1) (walk 2 10 0 (1201+2)) 29 18242619525 36484416584 30353092 = true := gap5_13_2_wh2_239_pl.down

theorem gap5_13_2_wp1201_199 : powLoop 1201 ((10^21-1)/1201+1) (walk 2 10 0 (1201+2)) 30 15189525 30353092 30353092 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_200 gap5_13_2_wh2_239

theorem gap5_13_2_wo_198 : testOdd (walkStepPred 2 10 1 15189525 30353092) 1 1201 = true := testOdd_one (or_right_true gap5_13_2_wp1201_199)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_240_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 50 1203 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_240 : testOdd (walkStepPred 2 10 1 15189525 30353092) 50 1203 = true := gap5_13_2_wo_240_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_241_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 9 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_241 : testOdd (walkStepPred 2 10 1 15189525 30353092) 9 1303 = true := gap5_13_2_wo_241_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_242_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 3 1321 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_242 : testOdd (walkStepPred 2 10 1 15189525 30353092) 3 1321 = true := gap5_13_2_wo_242_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_243_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 48 1327 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_243 : testOdd (walkStepPred 2 10 1 15189525 30353092) 48 1327 = true := gap5_13_2_wo_243_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_244_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 54 1423 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_244 : testOdd (walkStepPred 2 10 1 15189525 30353092) 54 1423 = true := gap5_13_2_wo_244_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_245_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 48 1531 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_245 : testOdd (walkStepPred 2 10 1 15189525 30353092) 48 1531 = true := gap5_13_2_wo_245_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_246_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 117 1627 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_246 : testOdd (walkStepPred 2 10 1 15189525 30353092) 117 1627 = true := gap5_13_2_wo_246_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_247_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 180 1861 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_247 : testOdd (walkStepPred 2 10 1 15189525 30353092) 180 1861 = true := gap5_13_2_wo_247_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_248_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 108 2221 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_248 : testOdd (walkStepPred 2 10 1 15189525 30353092) 108 2221 = true := gap5_13_2_wo_248_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_249_pl : PLift (testOdd (walkStepPred 2 10 1 15189525 30353092) 538 2437 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_249 : testOdd (walkStepPred 2 10 1 15189525 30353092) 538 2437 = true := gap5_13_2_wo_249_pl.down

theorem gap5_13_2_wc_250 : testOdd (walkStepPred 2 10 1 15189525 30353092) 16 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_197 gap5_13_2_wo_198

theorem gap5_13_2_wc_251 : testOdd (walkStepPred 2 10 1 15189525 30353092) 66 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_250 gap5_13_2_wo_240

theorem gap5_13_2_wc_252 : testOdd (walkStepPred 2 10 1 15189525 30353092) 75 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_251 gap5_13_2_wo_241

theorem gap5_13_2_wc_253 : testOdd (walkStepPred 2 10 1 15189525 30353092) 78 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_252 gap5_13_2_wo_242

theorem gap5_13_2_wc_254 : testOdd (walkStepPred 2 10 1 15189525 30353092) 126 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_253 gap5_13_2_wo_243

theorem gap5_13_2_wc_255 : testOdd (walkStepPred 2 10 1 15189525 30353092) 180 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_254 gap5_13_2_wo_244

theorem gap5_13_2_wc_256 : testOdd (walkStepPred 2 10 1 15189525 30353092) 228 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_255 gap5_13_2_wo_245

theorem gap5_13_2_wc_257 : testOdd (walkStepPred 2 10 1 15189525 30353092) 345 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_256 gap5_13_2_wo_246

theorem gap5_13_2_wc_258 : testOdd (walkStepPred 2 10 1 15189525 30353092) 525 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_257 gap5_13_2_wo_247

theorem gap5_13_2_wc_259 : testOdd (walkStepPred 2 10 1 15189525 30353092) 633 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_258 gap5_13_2_wo_248

theorem gap5_13_2_wc_260 : testOdd (walkStepPred 2 10 1 15189525 30353092) 1171 1171 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_259 gap5_13_2_wo_249

theorem gap5_13_2_wk_196 : walk 2 11 1 (577+2) 15189525 30353092 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_260

theorem gap5_13_2_wh1_195 : (Nat.ble ((10^21-1)/577+1) 15189525 || walk 2 11 1 (577+2) 15189525 30353092) = true := or_right_true gap5_13_2_wk_196

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_261_pl : PLift (powLoop 577 ((10^21-1)/577+1) (walk 2 11 1 (577+2)) 29 15189525 30353092 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_261 : powLoop 577 ((10^21-1)/577+1) (walk 2 11 1 (577+2)) 29 15189525 30353092 52514 = true := gap5_13_2_wh2_261_pl.down

theorem gap5_13_2_wp577_194 : powLoop 577 ((10^21-1)/577+1) (walk 2 11 1 (577+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_195 gap5_13_2_wh2_261

theorem gap5_13_2_wo_193 : testOdd (walkStepPred 2 11 2 26325 52514) 1 577 = true := testOdd_one (or_right_true gap5_13_2_wp577_194)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_262_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 579 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_262 : testOdd (walkStepPred 2 11 2 26325 52514) 11 579 = true := gap5_13_2_wo_262_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_267_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 5 1083 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_267 : testOdd (walkStepPred 2 10 1 15821325 31613428) 5 1083 = true := gap5_13_2_wo_267_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_272_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 106019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_272 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 106019 = true := gap5_13_2_wo_272_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_273_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 108419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_273 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 108419 = true := gap5_13_2_wo_273_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_274_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 110819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_274 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 110819 = true := gap5_13_2_wo_274_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_275_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 113219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_275 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 113219 = true := gap5_13_2_wo_275_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_276_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 115619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_276 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 115619 = true := gap5_13_2_wo_276_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_277_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 118019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_277 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 118019 = true := gap5_13_2_wo_277_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_278_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 120419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_278 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 120419 = true := gap5_13_2_wo_278_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_279_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 122819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_279 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 122819 = true := gap5_13_2_wo_279_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_280_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 125219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_280 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 125219 = true := gap5_13_2_wo_280_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_281_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 127619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_281 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 127619 = true := gap5_13_2_wo_281_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_282_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 130019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_282 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 130019 = true := gap5_13_2_wo_282_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_283_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 132419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_283 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 132419 = true := gap5_13_2_wo_283_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_284_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 134819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_284 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 134819 = true := gap5_13_2_wo_284_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_285_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 137219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_285 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 137219 = true := gap5_13_2_wo_285_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_286_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 139619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_286 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 139619 = true := gap5_13_2_wo_286_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_287_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 142019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_287 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 142019 = true := gap5_13_2_wo_287_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_288_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 144419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_288 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 144419 = true := gap5_13_2_wo_288_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_289_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 146819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_289 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 146819 = true := gap5_13_2_wo_289_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_290_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 149219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_290 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 149219 = true := gap5_13_2_wo_290_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_291_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 151619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_291 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 151619 = true := gap5_13_2_wo_291_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_292_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 154019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_292 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 154019 = true := gap5_13_2_wo_292_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_293_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 156419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_293 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 156419 = true := gap5_13_2_wo_293_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_294_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 158819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_294 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 158819 = true := gap5_13_2_wo_294_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_295_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 161219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_295 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 161219 = true := gap5_13_2_wo_295_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_296_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 163619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_296 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 163619 = true := gap5_13_2_wo_296_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_297_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 166019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_297 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 166019 = true := gap5_13_2_wo_297_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_298_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 168419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_298 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 168419 = true := gap5_13_2_wo_298_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_299_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 170819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_299 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 170819 = true := gap5_13_2_wo_299_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_300_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 173219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_300 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 173219 = true := gap5_13_2_wo_300_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_301_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 175619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_301 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 175619 = true := gap5_13_2_wo_301_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_302_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 178019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_302 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 178019 = true := gap5_13_2_wo_302_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_303_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 180419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_303 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 180419 = true := gap5_13_2_wo_303_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_304_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 182819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_304 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 182819 = true := gap5_13_2_wo_304_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_305_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 185219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_305 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 185219 = true := gap5_13_2_wo_305_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_306_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 187619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_306 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 187619 = true := gap5_13_2_wo_306_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_307_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 190019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_307 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 190019 = true := gap5_13_2_wo_307_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_308_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 192419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_308 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 192419 = true := gap5_13_2_wo_308_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_309_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 194819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_309 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 194819 = true := gap5_13_2_wo_309_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_310_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 197219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_310 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 197219 = true := gap5_13_2_wo_310_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_311_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 199619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_311 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 199619 = true := gap5_13_2_wo_311_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_312_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 202019 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_312 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 202019 = true := gap5_13_2_wo_312_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_313_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 204419 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_313 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 204419 = true := gap5_13_2_wo_313_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_314_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 206819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_314 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 206819 = true := gap5_13_2_wo_314_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_315_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 209219 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_315 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 1200 209219 = true := gap5_13_2_wo_315_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_316_pl : PLift (testOdd (walkStepPred 2 9 0 17292708225 34585090232) 211 211619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_316 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 211 211619 = true := gap5_13_2_wo_316_pl.down

theorem gap5_13_2_wc_317 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 2400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_272 gap5_13_2_wo_273

theorem gap5_13_2_wc_318 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 3600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_317 gap5_13_2_wo_274

theorem gap5_13_2_wc_319 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 4800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_318 gap5_13_2_wo_275

theorem gap5_13_2_wc_320 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 6000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_319 gap5_13_2_wo_276

theorem gap5_13_2_wc_321 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 7200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_320 gap5_13_2_wo_277

theorem gap5_13_2_wc_322 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 8400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_321 gap5_13_2_wo_278

theorem gap5_13_2_wc_323 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 9600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_322 gap5_13_2_wo_279

theorem gap5_13_2_wc_324 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 10800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_323 gap5_13_2_wo_280

theorem gap5_13_2_wc_325 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 12000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_324 gap5_13_2_wo_281

theorem gap5_13_2_wc_326 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 13200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_325 gap5_13_2_wo_282

theorem gap5_13_2_wc_327 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 14400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_326 gap5_13_2_wo_283

theorem gap5_13_2_wc_328 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 15600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_327 gap5_13_2_wo_284

theorem gap5_13_2_wc_329 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 16800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_328 gap5_13_2_wo_285

theorem gap5_13_2_wc_330 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 18000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_329 gap5_13_2_wo_286

theorem gap5_13_2_wc_331 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 19200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_330 gap5_13_2_wo_287

theorem gap5_13_2_wc_332 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 20400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_331 gap5_13_2_wo_288

theorem gap5_13_2_wc_333 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 21600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_332 gap5_13_2_wo_289

theorem gap5_13_2_wc_334 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 22800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_333 gap5_13_2_wo_290

theorem gap5_13_2_wc_335 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 24000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_334 gap5_13_2_wo_291

theorem gap5_13_2_wc_336 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 25200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_335 gap5_13_2_wo_292

theorem gap5_13_2_wc_337 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 26400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_336 gap5_13_2_wo_293

theorem gap5_13_2_wc_338 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 27600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_337 gap5_13_2_wo_294

theorem gap5_13_2_wc_339 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 28800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_338 gap5_13_2_wo_295

theorem gap5_13_2_wc_340 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 30000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_339 gap5_13_2_wo_296

theorem gap5_13_2_wc_341 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 31200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_340 gap5_13_2_wo_297

theorem gap5_13_2_wc_342 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 32400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_341 gap5_13_2_wo_298

theorem gap5_13_2_wc_343 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 33600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_342 gap5_13_2_wo_299

theorem gap5_13_2_wc_344 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 34800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_343 gap5_13_2_wo_300

theorem gap5_13_2_wc_345 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 36000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_344 gap5_13_2_wo_301

theorem gap5_13_2_wc_346 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 37200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_345 gap5_13_2_wo_302

theorem gap5_13_2_wc_347 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 38400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_346 gap5_13_2_wo_303

theorem gap5_13_2_wc_348 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 39600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_347 gap5_13_2_wo_304

theorem gap5_13_2_wc_349 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 40800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_348 gap5_13_2_wo_305

theorem gap5_13_2_wc_350 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 42000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_349 gap5_13_2_wo_306

theorem gap5_13_2_wc_351 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 43200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_350 gap5_13_2_wo_307

theorem gap5_13_2_wc_352 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 44400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_351 gap5_13_2_wo_308

theorem gap5_13_2_wc_353 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 45600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_352 gap5_13_2_wo_309

theorem gap5_13_2_wc_354 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 46800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_353 gap5_13_2_wo_310

theorem gap5_13_2_wc_355 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 48000 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_354 gap5_13_2_wo_311

theorem gap5_13_2_wc_356 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 49200 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_355 gap5_13_2_wo_312

theorem gap5_13_2_wc_357 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 50400 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_356 gap5_13_2_wo_313

theorem gap5_13_2_wc_358 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 51600 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_357 gap5_13_2_wo_314

theorem gap5_13_2_wc_359 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 52800 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_358 gap5_13_2_wo_315

theorem gap5_13_2_wc_360 : testOdd (walkStepPred 2 9 0 17292708225 34585090232) 53011 106019 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_359 gap5_13_2_wo_316

theorem gap5_13_2_wk_271 : walk 2 10 0 (1093+2) 17292708225 34585090232 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_360

theorem gap5_13_2_wh1_270 : (Nat.ble ((10^21-1)/1093+1) 17292708225 || walk 2 10 0 (1093+2) 17292708225 34585090232) = true := or_right_true gap5_13_2_wk_271

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_361_pl : PLift (powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 0 (1093+2)) 29 17292708225 34585090232 31613428 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_361 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 0 (1093+2)) 29 17292708225 34585090232 31613428 = true := gap5_13_2_wh2_361_pl.down

theorem gap5_13_2_wp1093_269 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 0 (1093+2)) 30 15821325 31613428 31613428 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_270 gap5_13_2_wh2_361

theorem gap5_13_2_wo_268 : testOdd (walkStepPred 2 10 1 15821325 31613428) 1 1093 = true := testOdd_one (or_right_true gap5_13_2_wp1093_269)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_362_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 14 1095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_362 : testOdd (walkStepPred 2 10 1 15821325 31613428) 14 1095 = true := gap5_13_2_wo_362_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_367_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 29541 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_367 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 29541 = true := gap5_13_2_wo_367_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_368_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 31941 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_368 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 31941 = true := gap5_13_2_wo_368_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_369_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 34341 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_369 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 34341 = true := gap5_13_2_wo_369_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_370_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 36741 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_370 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 36741 = true := gap5_13_2_wo_370_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_371_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 39141 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_371 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 39141 = true := gap5_13_2_wo_371_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_372_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 41541 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_372 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 41541 = true := gap5_13_2_wo_372_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_373_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 43941 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_373 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 43941 = true := gap5_13_2_wo_373_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_374_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 46341 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_374 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 46341 = true := gap5_13_2_wo_374_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_375_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 48741 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_375 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 48741 = true := gap5_13_2_wo_375_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_376_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 51141 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_376 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 51141 = true := gap5_13_2_wo_376_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_377_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 53541 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_377 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 53541 = true := gap5_13_2_wo_377_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_378_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 55941 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_378 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 1200 55941 = true := gap5_13_2_wo_378_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_379_pl : PLift (testOdd (walkStepPred 2 9 0 17767347975 35533493072) 372 58341 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_379 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 372 58341 = true := gap5_13_2_wo_379_pl.down

theorem gap5_13_2_wc_380 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 2400 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_367 gap5_13_2_wo_368

theorem gap5_13_2_wc_381 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 3600 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_380 gap5_13_2_wo_369

theorem gap5_13_2_wc_382 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 4800 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_381 gap5_13_2_wo_370

theorem gap5_13_2_wc_383 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 6000 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_382 gap5_13_2_wo_371

theorem gap5_13_2_wc_384 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 7200 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_383 gap5_13_2_wo_372

theorem gap5_13_2_wc_385 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 8400 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_384 gap5_13_2_wo_373

theorem gap5_13_2_wc_386 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 9600 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_385 gap5_13_2_wo_374

theorem gap5_13_2_wc_387 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 10800 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_386 gap5_13_2_wo_375

theorem gap5_13_2_wc_388 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 12000 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_387 gap5_13_2_wo_376

theorem gap5_13_2_wc_389 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 13200 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_388 gap5_13_2_wo_377

theorem gap5_13_2_wc_390 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 14400 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_389 gap5_13_2_wo_378

theorem gap5_13_2_wc_391 : testOdd (walkStepPred 2 9 0 17767347975 35533493072) 14772 29541 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_390 gap5_13_2_wo_379

theorem gap5_13_2_wk_366 : walk 2 10 0 (1123+2) 17767347975 35533493072 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_391

theorem gap5_13_2_wh1_365 : (Nat.ble ((10^21-1)/1123+1) 17767347975 || walk 2 10 0 (1123+2) 17767347975 35533493072) = true := or_right_true gap5_13_2_wk_366

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_392_pl : PLift (powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 0 (1123+2)) 29 17767347975 35533493072 31613428 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_392 : powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 0 (1123+2)) 29 17767347975 35533493072 31613428 = true := gap5_13_2_wh2_392_pl.down

theorem gap5_13_2_wp1123_364 : powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 0 (1123+2)) 30 15821325 31613428 31613428 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_365 gap5_13_2_wh2_392

theorem gap5_13_2_wo_363 : testOdd (walkStepPred 2 10 1 15821325 31613428) 1 1123 = true := testOdd_one (or_right_true gap5_13_2_wp1123_364)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_393_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 44 1125 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_393 : testOdd (walkStepPred 2 10 1 15821325 31613428) 44 1125 = true := gap5_13_2_wo_393_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_394_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 42 1213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_394 : testOdd (walkStepPred 2 10 1 15821325 31613428) 42 1213 = true := gap5_13_2_wo_394_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_395_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 75 1297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_395 : testOdd (walkStepPred 2 10 1 15821325 31613428) 75 1297 = true := gap5_13_2_wo_395_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_396_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 87 1447 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_396 : testOdd (walkStepPred 2 10 1 15821325 31613428) 87 1447 = true := gap5_13_2_wo_396_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_397_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 123 1621 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_397 : testOdd (walkStepPred 2 10 1 15821325 31613428) 123 1621 = true := gap5_13_2_wo_397_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_398_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 173 1867 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_398 : testOdd (walkStepPred 2 10 1 15821325 31613428) 173 1867 = true := gap5_13_2_wo_398_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_399_pl : PLift (testOdd (walkStepPred 2 10 1 15821325 31613428) 518 2213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_399 : testOdd (walkStepPred 2 10 1 15821325 31613428) 518 2213 = true := gap5_13_2_wo_399_pl.down

theorem gap5_13_2_wc_400 : testOdd (walkStepPred 2 10 1 15821325 31613428) 6 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_267 gap5_13_2_wo_268

theorem gap5_13_2_wc_401 : testOdd (walkStepPred 2 10 1 15821325 31613428) 20 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_400 gap5_13_2_wo_362

theorem gap5_13_2_wc_402 : testOdd (walkStepPred 2 10 1 15821325 31613428) 21 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_401 gap5_13_2_wo_363

theorem gap5_13_2_wc_403 : testOdd (walkStepPred 2 10 1 15821325 31613428) 65 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_402 gap5_13_2_wo_393

theorem gap5_13_2_wc_404 : testOdd (walkStepPred 2 10 1 15821325 31613428) 107 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_403 gap5_13_2_wo_394

theorem gap5_13_2_wc_405 : testOdd (walkStepPred 2 10 1 15821325 31613428) 182 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_404 gap5_13_2_wo_395

theorem gap5_13_2_wc_406 : testOdd (walkStepPred 2 10 1 15821325 31613428) 269 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_405 gap5_13_2_wo_396

theorem gap5_13_2_wc_407 : testOdd (walkStepPred 2 10 1 15821325 31613428) 392 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_406 gap5_13_2_wo_397

theorem gap5_13_2_wc_408 : testOdd (walkStepPred 2 10 1 15821325 31613428) 565 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_407 gap5_13_2_wo_398

theorem gap5_13_2_wc_409 : testOdd (walkStepPred 2 10 1 15821325 31613428) 1083 1083 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_408 gap5_13_2_wo_399

theorem gap5_13_2_wk_266 : walk 2 11 1 (601+2) 15821325 31613428 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_409

theorem gap5_13_2_wh1_265 : (Nat.ble ((10^21-1)/601+1) 15821325 || walk 2 11 1 (601+2) 15821325 31613428) = true := or_right_true gap5_13_2_wk_266

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_410_pl : PLift (powLoop 601 ((10^21-1)/601+1) (walk 2 11 1 (601+2)) 29 15821325 31613428 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_410 : powLoop 601 ((10^21-1)/601+1) (walk 2 11 1 (601+2)) 29 15821325 31613428 52514 = true := gap5_13_2_wh2_410_pl.down

theorem gap5_13_2_wp601_264 : powLoop 601 ((10^21-1)/601+1) (walk 2 11 1 (601+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_265 gap5_13_2_wh2_410

theorem gap5_13_2_wo_263 : testOdd (walkStepPred 2 11 2 26325 52514) 1 601 = true := testOdd_one (or_right_true gap5_13_2_wp601_264)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_411_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 603 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_411 : testOdd (walkStepPred 2 11 2 26325 52514) 2 603 = true := gap5_13_2_wo_411_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_416_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 12 1063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_416 : testOdd (walkStepPred 2 10 1 15979275 31928512) 12 1063 = true := gap5_13_2_wo_416_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_421_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 48063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_421 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 48063 = true := gap5_13_2_wo_421_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_422_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 50463 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_422 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 50463 = true := gap5_13_2_wo_422_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_423_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 52863 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_423 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 52863 = true := gap5_13_2_wo_423_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_424_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 55263 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_424 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 55263 = true := gap5_13_2_wo_424_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_425_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 57663 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_425 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 57663 = true := gap5_13_2_wo_425_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_426_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 60063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_426 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 60063 = true := gap5_13_2_wo_426_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_427_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 62463 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_427 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 62463 = true := gap5_13_2_wo_427_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_428_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 64863 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_428 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 64863 = true := gap5_13_2_wo_428_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_429_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 67263 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_429 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 67263 = true := gap5_13_2_wo_429_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_430_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 69663 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_430 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 69663 = true := gap5_13_2_wo_430_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_431_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 72063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_431 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 72063 = true := gap5_13_2_wo_431_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_432_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 74463 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_432 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 74463 = true := gap5_13_2_wo_432_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_433_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 76863 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_433 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 76863 = true := gap5_13_2_wo_433_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_434_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 79263 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_434 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 79263 = true := gap5_13_2_wo_434_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_435_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 81663 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_435 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 81663 = true := gap5_13_2_wo_435_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_436_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 84063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_436 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 84063 = true := gap5_13_2_wo_436_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_437_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 86463 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_437 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 86463 = true := gap5_13_2_wo_437_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_438_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 88863 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_438 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 88863 = true := gap5_13_2_wo_438_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_439_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 91263 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_439 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 91263 = true := gap5_13_2_wo_439_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_440_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 93663 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_440 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 1200 93663 = true := gap5_13_2_wo_440_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_441_pl : PLift (testOdd (walkStepPred 2 9 0 17369471925 34738221056) 32 96063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_441 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 32 96063 = true := gap5_13_2_wo_441_pl.down

theorem gap5_13_2_wc_442 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 2400 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_421 gap5_13_2_wo_422

theorem gap5_13_2_wc_443 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 3600 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_442 gap5_13_2_wo_423

theorem gap5_13_2_wc_444 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 4800 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_443 gap5_13_2_wo_424

theorem gap5_13_2_wc_445 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 6000 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_444 gap5_13_2_wo_425

theorem gap5_13_2_wc_446 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 7200 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_445 gap5_13_2_wo_426

theorem gap5_13_2_wc_447 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 8400 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_446 gap5_13_2_wo_427

theorem gap5_13_2_wc_448 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 9600 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_447 gap5_13_2_wo_428

theorem gap5_13_2_wc_449 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 10800 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_448 gap5_13_2_wo_429

theorem gap5_13_2_wc_450 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 12000 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_449 gap5_13_2_wo_430

theorem gap5_13_2_wc_451 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 13200 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_450 gap5_13_2_wo_431

theorem gap5_13_2_wc_452 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 14400 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_451 gap5_13_2_wo_432

theorem gap5_13_2_wc_453 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 15600 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_452 gap5_13_2_wo_433

theorem gap5_13_2_wc_454 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 16800 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_453 gap5_13_2_wo_434

theorem gap5_13_2_wc_455 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 18000 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_454 gap5_13_2_wo_435

theorem gap5_13_2_wc_456 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 19200 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_455 gap5_13_2_wo_436

theorem gap5_13_2_wc_457 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 20400 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_456 gap5_13_2_wo_437

theorem gap5_13_2_wc_458 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 21600 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_457 gap5_13_2_wo_438

theorem gap5_13_2_wc_459 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 22800 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_458 gap5_13_2_wo_439

theorem gap5_13_2_wc_460 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 24000 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_459 gap5_13_2_wo_440

theorem gap5_13_2_wc_461 : testOdd (walkStepPred 2 9 0 17369471925 34738221056) 24032 48063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_460 gap5_13_2_wo_441

theorem gap5_13_2_wk_420 : walk 2 10 0 (1087+2) 17369471925 34738221056 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_461

theorem gap5_13_2_wh1_419 : (Nat.ble ((10^21-1)/1087+1) 17369471925 || walk 2 10 0 (1087+2) 17369471925 34738221056) = true := or_right_true gap5_13_2_wk_420

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_462_pl : PLift (powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 0 (1087+2)) 29 17369471925 34738221056 31928512 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_462 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 0 (1087+2)) 29 17369471925 34738221056 31928512 = true := gap5_13_2_wh2_462_pl.down

theorem gap5_13_2_wp1087_418 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 0 (1087+2)) 30 15979275 31928512 31928512 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_419 gap5_13_2_wh2_462

theorem gap5_13_2_wo_417 : testOdd (walkStepPred 2 10 1 15979275 31928512) 1 1087 = true := testOdd_one (or_right_true gap5_13_2_wp1087_418)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_463_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 17 1089 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_463 : testOdd (walkStepPred 2 10 1 15979275 31928512) 17 1089 = true := gap5_13_2_wo_463_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_468_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 19893 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_468 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 19893 = true := gap5_13_2_wo_468_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_469_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 22293 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_469 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 22293 = true := gap5_13_2_wo_469_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_470_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 24693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_470 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 24693 = true := gap5_13_2_wo_470_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_471_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 27093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_471 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 27093 = true := gap5_13_2_wo_471_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_472_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 29493 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_472 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 29493 = true := gap5_13_2_wo_472_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_473_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 31893 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_473 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 31893 = true := gap5_13_2_wo_473_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_474_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 34293 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_474 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 34293 = true := gap5_13_2_wo_474_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_475_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 36693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_475 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 1200 36693 = true := gap5_13_2_wo_475_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_476_pl : PLift (testOdd (walkStepPred 2 9 0 17944725825 35887647488) 347 39093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_476 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 347 39093 = true := gap5_13_2_wo_476_pl.down

theorem gap5_13_2_wc_477 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 2400 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_468 gap5_13_2_wo_469

theorem gap5_13_2_wc_478 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 3600 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_477 gap5_13_2_wo_470

theorem gap5_13_2_wc_479 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 4800 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_478 gap5_13_2_wo_471

theorem gap5_13_2_wc_480 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 6000 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_479 gap5_13_2_wo_472

theorem gap5_13_2_wc_481 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 7200 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_480 gap5_13_2_wo_473

theorem gap5_13_2_wc_482 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 8400 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_481 gap5_13_2_wo_474

theorem gap5_13_2_wc_483 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 9600 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_482 gap5_13_2_wo_475

theorem gap5_13_2_wc_484 : testOdd (walkStepPred 2 9 0 17944725825 35887647488) 9947 19893 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_483 gap5_13_2_wo_476

theorem gap5_13_2_wk_467 : walk 2 10 0 (1123+2) 17944725825 35887647488 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_484

theorem gap5_13_2_wh1_466 : (Nat.ble ((10^21-1)/1123+1) 17944725825 || walk 2 10 0 (1123+2) 17944725825 35887647488) = true := or_right_true gap5_13_2_wk_467

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_485_pl : PLift (powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 0 (1123+2)) 29 17944725825 35887647488 31928512 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_485 : powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 0 (1123+2)) 29 17944725825 35887647488 31928512 = true := gap5_13_2_wh2_485_pl.down

theorem gap5_13_2_wp1123_465 : powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 0 (1123+2)) 30 15979275 31928512 31928512 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_466 gap5_13_2_wh2_485

theorem gap5_13_2_wo_464 : testOdd (walkStepPred 2 10 1 15979275 31928512) 1 1123 = true := testOdd_one (or_right_true gap5_13_2_wp1123_465)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_486_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 23 1125 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_486 : testOdd (walkStepPred 2 10 1 15979275 31928512) 23 1125 = true := gap5_13_2_wo_486_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_487_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 15 1171 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_487 : testOdd (walkStepPred 2 10 1 15979275 31928512) 15 1171 = true := gap5_13_2_wo_487_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_488_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 51 1201 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_488 : testOdd (walkStepPred 2 10 1 15979275 31928512) 51 1201 = true := gap5_13_2_wo_488_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_489_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 90 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_489 : testOdd (walkStepPred 2 10 1 15979275 31928512) 90 1303 = true := gap5_13_2_wo_489_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_490_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 105 1483 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_490 : testOdd (walkStepPred 2 10 1 15979275 31928512) 105 1483 = true := gap5_13_2_wo_490_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_491_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 84 1693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_491 : testOdd (walkStepPred 2 10 1 15979275 31928512) 84 1693 = true := gap5_13_2_wo_491_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_492_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 309 1861 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_492 : testOdd (walkStepPred 2 10 1 15979275 31928512) 309 1861 = true := gap5_13_2_wo_492_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_493_pl : PLift (testOdd (walkStepPred 2 10 1 15979275 31928512) 357 2479 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_493 : testOdd (walkStepPred 2 10 1 15979275 31928512) 357 2479 = true := gap5_13_2_wo_493_pl.down

theorem gap5_13_2_wc_494 : testOdd (walkStepPred 2 10 1 15979275 31928512) 13 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_416 gap5_13_2_wo_417

theorem gap5_13_2_wc_495 : testOdd (walkStepPred 2 10 1 15979275 31928512) 30 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_494 gap5_13_2_wo_463

theorem gap5_13_2_wc_496 : testOdd (walkStepPred 2 10 1 15979275 31928512) 31 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_495 gap5_13_2_wo_464

theorem gap5_13_2_wc_497 : testOdd (walkStepPred 2 10 1 15979275 31928512) 54 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_496 gap5_13_2_wo_486

theorem gap5_13_2_wc_498 : testOdd (walkStepPred 2 10 1 15979275 31928512) 69 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_497 gap5_13_2_wo_487

theorem gap5_13_2_wc_499 : testOdd (walkStepPred 2 10 1 15979275 31928512) 120 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_498 gap5_13_2_wo_488

theorem gap5_13_2_wc_500 : testOdd (walkStepPred 2 10 1 15979275 31928512) 210 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_499 gap5_13_2_wo_489

theorem gap5_13_2_wc_501 : testOdd (walkStepPred 2 10 1 15979275 31928512) 315 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_500 gap5_13_2_wo_490

theorem gap5_13_2_wc_502 : testOdd (walkStepPred 2 10 1 15979275 31928512) 399 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_501 gap5_13_2_wo_491

theorem gap5_13_2_wc_503 : testOdd (walkStepPred 2 10 1 15979275 31928512) 708 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_502 gap5_13_2_wo_492

theorem gap5_13_2_wc_504 : testOdd (walkStepPred 2 10 1 15979275 31928512) 1065 1063 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_503 gap5_13_2_wo_493

theorem gap5_13_2_wk_415 : walk 2 11 1 (607+2) 15979275 31928512 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_504

theorem gap5_13_2_wh1_414 : (Nat.ble ((10^21-1)/607+1) 15979275 || walk 2 11 1 (607+2) 15979275 31928512) = true := or_right_true gap5_13_2_wk_415

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_505_pl : PLift (powLoop 607 ((10^21-1)/607+1) (walk 2 11 1 (607+2)) 29 15979275 31928512 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_505 : powLoop 607 ((10^21-1)/607+1) (walk 2 11 1 (607+2)) 29 15979275 31928512 52514 = true := gap5_13_2_wh2_505_pl.down

theorem gap5_13_2_wp607_413 : powLoop 607 ((10^21-1)/607+1) (walk 2 11 1 (607+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_414 gap5_13_2_wh2_505

theorem gap5_13_2_wo_412 : testOdd (walkStepPred 2 11 2 26325 52514) 1 607 = true := testOdd_one (or_right_true gap5_13_2_wp607_413)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_506_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 609 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_506 : testOdd (walkStepPred 2 11 2 26325 52514) 2 609 = true := gap5_13_2_wo_506_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_511_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 8 1047 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_511 : testOdd (walkStepPred 2 10 1 16137225 32243596) 8 1047 = true := gap5_13_2_wo_511_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_516_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 61905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_516 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 61905 = true := gap5_13_2_wo_516_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_517_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 64305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_517 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 64305 = true := gap5_13_2_wo_517_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_518_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 66705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_518 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 66705 = true := gap5_13_2_wo_518_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_519_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 69105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_519 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 69105 = true := gap5_13_2_wo_519_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_520_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 71505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_520 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 71505 = true := gap5_13_2_wo_520_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_521_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 73905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_521 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 73905 = true := gap5_13_2_wo_521_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_522_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 76305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_522 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 76305 = true := gap5_13_2_wo_522_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_523_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 78705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_523 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 78705 = true := gap5_13_2_wo_523_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_524_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 81105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_524 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 81105 = true := gap5_13_2_wo_524_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_525_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 83505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_525 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 83505 = true := gap5_13_2_wo_525_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_526_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 85905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_526 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 85905 = true := gap5_13_2_wo_526_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_527_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 88305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_527 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 88305 = true := gap5_13_2_wo_527_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_528_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 90705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_528 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 90705 = true := gap5_13_2_wo_528_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_529_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 93105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_529 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 93105 = true := gap5_13_2_wo_529_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_530_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 95505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_530 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 95505 = true := gap5_13_2_wo_530_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_531_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 97905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_531 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 97905 = true := gap5_13_2_wo_531_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_532_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 100305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_532 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 100305 = true := gap5_13_2_wo_532_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_533_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 102705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_533 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 102705 = true := gap5_13_2_wo_533_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_534_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 105105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_534 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 105105 = true := gap5_13_2_wo_534_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_535_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 107505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_535 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 107505 = true := gap5_13_2_wo_535_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_536_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 109905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_536 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 109905 = true := gap5_13_2_wo_536_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_537_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 112305 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_537 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 112305 = true := gap5_13_2_wo_537_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_538_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 114705 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_538 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 114705 = true := gap5_13_2_wo_538_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_539_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 117105 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_539 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 117105 = true := gap5_13_2_wo_539_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_540_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 119505 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_540 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 1200 119505 = true := gap5_13_2_wo_540_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_541_pl : PLift (testOdd (walkStepPred 2 9 0 17153870175 34307186144) 953 121905 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_541 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 953 121905 = true := gap5_13_2_wo_541_pl.down

theorem gap5_13_2_wc_542 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 2400 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_516 gap5_13_2_wo_517

theorem gap5_13_2_wc_543 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 3600 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_542 gap5_13_2_wo_518

theorem gap5_13_2_wc_544 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 4800 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_543 gap5_13_2_wo_519

theorem gap5_13_2_wc_545 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 6000 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_544 gap5_13_2_wo_520

theorem gap5_13_2_wc_546 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 7200 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_545 gap5_13_2_wo_521

theorem gap5_13_2_wc_547 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 8400 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_546 gap5_13_2_wo_522

theorem gap5_13_2_wc_548 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 9600 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_547 gap5_13_2_wo_523

theorem gap5_13_2_wc_549 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 10800 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_548 gap5_13_2_wo_524

theorem gap5_13_2_wc_550 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 12000 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_549 gap5_13_2_wo_525

theorem gap5_13_2_wc_551 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 13200 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_550 gap5_13_2_wo_526

theorem gap5_13_2_wc_552 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 14400 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_551 gap5_13_2_wo_527

theorem gap5_13_2_wc_553 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 15600 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_552 gap5_13_2_wo_528

theorem gap5_13_2_wc_554 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 16800 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_553 gap5_13_2_wo_529

theorem gap5_13_2_wc_555 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 18000 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_554 gap5_13_2_wo_530

theorem gap5_13_2_wc_556 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 19200 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_555 gap5_13_2_wo_531

theorem gap5_13_2_wc_557 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 20400 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_556 gap5_13_2_wo_532

theorem gap5_13_2_wc_558 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 21600 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_557 gap5_13_2_wo_533

theorem gap5_13_2_wc_559 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 22800 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_558 gap5_13_2_wo_534

theorem gap5_13_2_wc_560 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 24000 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_559 gap5_13_2_wo_535

theorem gap5_13_2_wc_561 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 25200 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_560 gap5_13_2_wo_536

theorem gap5_13_2_wc_562 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 26400 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_561 gap5_13_2_wo_537

theorem gap5_13_2_wc_563 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 27600 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_562 gap5_13_2_wo_538

theorem gap5_13_2_wc_564 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 28800 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_563 gap5_13_2_wo_539

theorem gap5_13_2_wc_565 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 30000 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_564 gap5_13_2_wo_540

theorem gap5_13_2_wc_566 : testOdd (walkStepPred 2 9 0 17153870175 34307186144) 30953 61905 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_565 gap5_13_2_wo_541

theorem gap5_13_2_wk_515 : walk 2 10 0 (1063+2) 17153870175 34307186144 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_566

theorem gap5_13_2_wh1_514 : (Nat.ble ((10^21-1)/1063+1) 17153870175 || walk 2 10 0 (1063+2) 17153870175 34307186144) = true := or_right_true gap5_13_2_wk_515

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_567_pl : PLift (powLoop 1063 ((10^21-1)/1063+1) (walk 2 10 0 (1063+2)) 29 17153870175 34307186144 32243596 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_567 : powLoop 1063 ((10^21-1)/1063+1) (walk 2 10 0 (1063+2)) 29 17153870175 34307186144 32243596 = true := gap5_13_2_wh2_567_pl.down

theorem gap5_13_2_wp1063_513 : powLoop 1063 ((10^21-1)/1063+1) (walk 2 10 0 (1063+2)) 30 16137225 32243596 32243596 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_514 gap5_13_2_wh2_567

theorem gap5_13_2_wo_512 : testOdd (walkStepPred 2 10 1 16137225 32243596) 1 1063 = true := testOdd_one (or_right_true gap5_13_2_wp1063_513)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_568_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 11 1065 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_568 : testOdd (walkStepPred 2 10 1 16137225 32243596) 11 1065 = true := gap5_13_2_wo_568_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_573_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 27097 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_573 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 27097 = true := gap5_13_2_wo_573_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_574_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 29497 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_574 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 29497 = true := gap5_13_2_wo_574_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_575_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 31897 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_575 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 31897 = true := gap5_13_2_wo_575_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_576_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 34297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_576 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 34297 = true := gap5_13_2_wo_576_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_577_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 36697 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_577 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 36697 = true := gap5_13_2_wo_577_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_578_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 39097 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_578 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 39097 = true := gap5_13_2_wo_578_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_579_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 41497 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_579 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 41497 = true := gap5_13_2_wo_579_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_580_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 43897 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_580 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 43897 = true := gap5_13_2_wo_580_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_581_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 46297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_581 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 46297 = true := gap5_13_2_wo_581_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_582_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 48697 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_582 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 48697 = true := gap5_13_2_wo_582_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_583_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 51097 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_583 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 1200 51097 = true := gap5_13_2_wo_583_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_584_pl : PLift (testOdd (walkStepPred 2 9 0 17541163575 35081032448) 349 53497 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_584 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 349 53497 = true := gap5_13_2_wo_584_pl.down

theorem gap5_13_2_wc_585 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 2400 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_573 gap5_13_2_wo_574

theorem gap5_13_2_wc_586 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 3600 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_585 gap5_13_2_wo_575

theorem gap5_13_2_wc_587 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 4800 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_586 gap5_13_2_wo_576

theorem gap5_13_2_wc_588 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 6000 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_587 gap5_13_2_wo_577

theorem gap5_13_2_wc_589 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 7200 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_588 gap5_13_2_wo_578

theorem gap5_13_2_wc_590 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 8400 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_589 gap5_13_2_wo_579

theorem gap5_13_2_wc_591 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 9600 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_590 gap5_13_2_wo_580

theorem gap5_13_2_wc_592 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 10800 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_591 gap5_13_2_wo_581

theorem gap5_13_2_wc_593 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 12000 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_592 gap5_13_2_wo_582

theorem gap5_13_2_wc_594 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 13200 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_593 gap5_13_2_wo_583

theorem gap5_13_2_wc_595 : testOdd (walkStepPred 2 9 0 17541163575 35081032448) 13549 27097 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_594 gap5_13_2_wo_584

theorem gap5_13_2_wk_572 : walk 2 10 0 (1087+2) 17541163575 35081032448 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_595

theorem gap5_13_2_wh1_571 : (Nat.ble ((10^21-1)/1087+1) 17541163575 || walk 2 10 0 (1087+2) 17541163575 35081032448) = true := or_right_true gap5_13_2_wk_572

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_596_pl : PLift (powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 0 (1087+2)) 29 17541163575 35081032448 32243596 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_596 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 0 (1087+2)) 29 17541163575 35081032448 32243596 = true := gap5_13_2_wh2_596_pl.down

theorem gap5_13_2_wp1087_570 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 0 (1087+2)) 30 16137225 32243596 32243596 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_571 gap5_13_2_wh2_596

theorem gap5_13_2_wo_569 : testOdd (walkStepPred 2 10 1 16137225 32243596) 1 1087 = true := testOdd_one (or_right_true gap5_13_2_wp1087_570)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_597_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 2 1089 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_597 : testOdd (walkStepPred 2 10 1 16137225 32243596) 2 1089 = true := gap5_13_2_wo_597_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_602_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 23837 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_602 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 23837 = true := gap5_13_2_wo_602_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_603_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 26237 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_603 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 26237 = true := gap5_13_2_wo_603_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_604_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 28637 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_604 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 28637 = true := gap5_13_2_wo_604_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_605_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 31037 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_605 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 31037 = true := gap5_13_2_wo_605_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_606_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 33437 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_606 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 33437 = true := gap5_13_2_wo_606_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_607_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 35837 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_607 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 35837 = true := gap5_13_2_wo_607_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_608_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 38237 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_608 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 38237 = true := gap5_13_2_wo_608_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_609_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 40637 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_609 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 40637 = true := gap5_13_2_wo_609_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_610_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 43037 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_610 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1200 43037 = true := gap5_13_2_wo_610_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_611_pl : PLift (testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1120 45437 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_611 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 1120 45437 = true := gap5_13_2_wo_611_pl.down

theorem gap5_13_2_wc_612 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 2400 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_602 gap5_13_2_wo_603

theorem gap5_13_2_wc_613 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 3600 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_612 gap5_13_2_wo_604

theorem gap5_13_2_wc_614 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 4800 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_613 gap5_13_2_wo_605

theorem gap5_13_2_wc_615 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 6000 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_614 gap5_13_2_wo_606

theorem gap5_13_2_wc_616 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 7200 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_615 gap5_13_2_wo_607

theorem gap5_13_2_wc_617 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 8400 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_616 gap5_13_2_wo_608

theorem gap5_13_2_wc_618 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 9600 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_617 gap5_13_2_wo_609

theorem gap5_13_2_wc_619 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 10800 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_618 gap5_13_2_wo_610

theorem gap5_13_2_wc_620 : testOdd (walkStepPred 2 9 0 17637986925 35274494024) 11920 23837 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_619 gap5_13_2_wo_611

theorem gap5_13_2_wk_601 : walk 2 10 0 (1093+2) 17637986925 35274494024 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_620

theorem gap5_13_2_wh1_600 : (Nat.ble ((10^21-1)/1093+1) 17637986925 || walk 2 10 0 (1093+2) 17637986925 35274494024) = true := or_right_true gap5_13_2_wk_601

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_621_pl : PLift (powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 0 (1093+2)) 29 17637986925 35274494024 32243596 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_621 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 0 (1093+2)) 29 17637986925 35274494024 32243596 = true := gap5_13_2_wh2_621_pl.down

theorem gap5_13_2_wp1093_599 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 0 (1093+2)) 30 16137225 32243596 32243596 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_600 gap5_13_2_wh2_621

theorem gap5_13_2_wo_598 : testOdd (walkStepPred 2 10 1 16137225 32243596) 1 1093 = true := testOdd_one (or_right_true gap5_13_2_wp1093_599)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_622_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 29 1095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_622 : testOdd (walkStepPred 2 10 1 16137225 32243596) 29 1095 = true := gap5_13_2_wo_622_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_623_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 9 1153 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_623 : testOdd (walkStepPred 2 10 1 16137225 32243596) 9 1153 = true := gap5_13_2_wo_623_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_624_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 60 1171 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_624 : testOdd (walkStepPred 2 10 1 16137225 32243596) 60 1171 = true := gap5_13_2_wo_624_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_625_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 18 1291 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_625 : testOdd (walkStepPred 2 10 1 16137225 32243596) 18 1291 = true := gap5_13_2_wo_625_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_626_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 120 1327 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_626 : testOdd (walkStepPred 2 10 1 16137225 32243596) 120 1327 = true := gap5_13_2_wo_626_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_627_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 117 1567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_627 : testOdd (walkStepPred 2 10 1 16137225 32243596) 117 1567 = true := gap5_13_2_wo_627_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_628_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 171 1801 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_628 : testOdd (walkStepPred 2 10 1 16137225 32243596) 171 1801 = true := gap5_13_2_wo_628_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_629_pl : PLift (testOdd (walkStepPred 2 10 1 16137225 32243596) 499 2143 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_629 : testOdd (walkStepPred 2 10 1 16137225 32243596) 499 2143 = true := gap5_13_2_wo_629_pl.down

theorem gap5_13_2_wc_630 : testOdd (walkStepPred 2 10 1 16137225 32243596) 9 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_511 gap5_13_2_wo_512

theorem gap5_13_2_wc_631 : testOdd (walkStepPred 2 10 1 16137225 32243596) 20 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_630 gap5_13_2_wo_568

theorem gap5_13_2_wc_632 : testOdd (walkStepPred 2 10 1 16137225 32243596) 21 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_631 gap5_13_2_wo_569

theorem gap5_13_2_wc_633 : testOdd (walkStepPred 2 10 1 16137225 32243596) 23 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_632 gap5_13_2_wo_597

theorem gap5_13_2_wc_634 : testOdd (walkStepPred 2 10 1 16137225 32243596) 24 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_633 gap5_13_2_wo_598

theorem gap5_13_2_wc_635 : testOdd (walkStepPred 2 10 1 16137225 32243596) 53 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_634 gap5_13_2_wo_622

theorem gap5_13_2_wc_636 : testOdd (walkStepPred 2 10 1 16137225 32243596) 62 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_635 gap5_13_2_wo_623

theorem gap5_13_2_wc_637 : testOdd (walkStepPred 2 10 1 16137225 32243596) 122 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_636 gap5_13_2_wo_624

theorem gap5_13_2_wc_638 : testOdd (walkStepPred 2 10 1 16137225 32243596) 140 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_637 gap5_13_2_wo_625

theorem gap5_13_2_wc_639 : testOdd (walkStepPred 2 10 1 16137225 32243596) 260 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_638 gap5_13_2_wo_626

theorem gap5_13_2_wc_640 : testOdd (walkStepPred 2 10 1 16137225 32243596) 377 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_639 gap5_13_2_wo_627

theorem gap5_13_2_wc_641 : testOdd (walkStepPred 2 10 1 16137225 32243596) 548 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_640 gap5_13_2_wo_628

theorem gap5_13_2_wc_642 : testOdd (walkStepPred 2 10 1 16137225 32243596) 1047 1047 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_641 gap5_13_2_wo_629

theorem gap5_13_2_wk_510 : walk 2 11 1 (613+2) 16137225 32243596 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_642

theorem gap5_13_2_wh1_509 : (Nat.ble ((10^21-1)/613+1) 16137225 || walk 2 11 1 (613+2) 16137225 32243596) = true := or_right_true gap5_13_2_wk_510

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_643_pl : PLift (powLoop 613 ((10^21-1)/613+1) (walk 2 11 1 (613+2)) 29 16137225 32243596 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_643 : powLoop 613 ((10^21-1)/613+1) (walk 2 11 1 (613+2)) 29 16137225 32243596 52514 = true := gap5_13_2_wh2_643_pl.down

theorem gap5_13_2_wp613_508 : powLoop 613 ((10^21-1)/613+1) (walk 2 11 1 (613+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_509 gap5_13_2_wh2_643

theorem gap5_13_2_wo_507 : testOdd (walkStepPred 2 11 2 26325 52514) 1 613 = true := testOdd_one (or_right_true gap5_13_2_wp613_508)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_644_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 8 615 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_644 : testOdd (walkStepPred 2 11 2 26325 52514) 8 615 = true := gap5_13_2_wo_644_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_649_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 12 997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_649 : testOdd (walkStepPred 2 10 1 16611075 33188848) 12 997 = true := gap5_13_2_wo_649_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_654_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 41747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_654 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 41747 = true := gap5_13_2_wo_654_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_655_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 44147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_655 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 44147 = true := gap5_13_2_wo_655_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_656_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 46547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_656 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 46547 = true := gap5_13_2_wo_656_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_657_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 48947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_657 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 48947 = true := gap5_13_2_wo_657_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_658_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 51347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_658 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 51347 = true := gap5_13_2_wo_658_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_659_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 53747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_659 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 53747 = true := gap5_13_2_wo_659_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_660_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 56147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_660 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 56147 = true := gap5_13_2_wo_660_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_661_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 58547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_661 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 58547 = true := gap5_13_2_wo_661_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_662_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 60947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_662 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 60947 = true := gap5_13_2_wo_662_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_663_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 63347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_663 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 63347 = true := gap5_13_2_wo_663_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_664_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 65747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_664 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 65747 = true := gap5_13_2_wo_664_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_665_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 68147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_665 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 68147 = true := gap5_13_2_wo_665_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_666_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 70547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_666 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 70547 = true := gap5_13_2_wo_666_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_667_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 72947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_667 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 72947 = true := gap5_13_2_wo_667_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_668_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 75347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_668 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 75347 = true := gap5_13_2_wo_668_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_669_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 77747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_669 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 77747 = true := gap5_13_2_wo_669_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_670_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 80147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_670 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 1200 80147 = true := gap5_13_2_wo_670_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_671_pl : PLift (testOdd (walkStepPred 2 9 0 16959907575 33919002656) 475 82547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_671 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 475 82547 = true := gap5_13_2_wo_671_pl.down

theorem gap5_13_2_wc_672 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 2400 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_654 gap5_13_2_wo_655

theorem gap5_13_2_wc_673 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 3600 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_672 gap5_13_2_wo_656

theorem gap5_13_2_wc_674 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 4800 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_673 gap5_13_2_wo_657

theorem gap5_13_2_wc_675 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 6000 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_674 gap5_13_2_wo_658

theorem gap5_13_2_wc_676 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 7200 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_675 gap5_13_2_wo_659

theorem gap5_13_2_wc_677 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 8400 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_676 gap5_13_2_wo_660

theorem gap5_13_2_wc_678 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 9600 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_677 gap5_13_2_wo_661

theorem gap5_13_2_wc_679 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 10800 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_678 gap5_13_2_wo_662

theorem gap5_13_2_wc_680 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 12000 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_679 gap5_13_2_wo_663

theorem gap5_13_2_wc_681 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 13200 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_680 gap5_13_2_wo_664

theorem gap5_13_2_wc_682 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 14400 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_681 gap5_13_2_wo_665

theorem gap5_13_2_wc_683 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 15600 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_682 gap5_13_2_wo_666

theorem gap5_13_2_wc_684 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 16800 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_683 gap5_13_2_wo_667

theorem gap5_13_2_wc_685 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 18000 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_684 gap5_13_2_wo_668

theorem gap5_13_2_wc_686 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 19200 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_685 gap5_13_2_wo_669

theorem gap5_13_2_wc_687 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 20400 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_686 gap5_13_2_wo_670

theorem gap5_13_2_wc_688 : testOdd (walkStepPred 2 9 0 16959907575 33919002656) 20875 41747 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_687 gap5_13_2_wo_671

theorem gap5_13_2_wk_653 : walk 2 10 0 (1021+2) 16959907575 33919002656 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_688

theorem gap5_13_2_wh1_652 : (Nat.ble ((10^21-1)/1021+1) 16959907575 || walk 2 10 0 (1021+2) 16959907575 33919002656) = true := or_right_true gap5_13_2_wk_653

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_689_pl : PLift (powLoop 1021 ((10^21-1)/1021+1) (walk 2 10 0 (1021+2)) 29 16959907575 33919002656 33188848 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_689 : powLoop 1021 ((10^21-1)/1021+1) (walk 2 10 0 (1021+2)) 29 16959907575 33919002656 33188848 = true := gap5_13_2_wh2_689_pl.down

theorem gap5_13_2_wp1021_651 : powLoop 1021 ((10^21-1)/1021+1) (walk 2 10 0 (1021+2)) 30 16611075 33188848 33188848 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_652 gap5_13_2_wh2_689

theorem gap5_13_2_wo_650 : testOdd (walkStepPred 2 10 1 16611075 33188848) 1 1021 = true := testOdd_one (or_right_true gap5_13_2_wp1021_651)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_690_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 5 1023 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_690 : testOdd (walkStepPred 2 10 1 16611075 33188848) 5 1023 = true := gap5_13_2_wo_690_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_695_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 28313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_695 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 28313 = true := gap5_13_2_wo_695_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_696_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 30713 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_696 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 30713 = true := gap5_13_2_wo_696_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_697_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 33113 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_697 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 33113 = true := gap5_13_2_wo_697_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_698_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 35513 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_698 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 35513 = true := gap5_13_2_wo_698_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_699_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 37913 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_699 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 37913 = true := gap5_13_2_wo_699_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_700_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 40313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_700 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 40313 = true := gap5_13_2_wo_700_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_701_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 42713 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_701 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 42713 = true := gap5_13_2_wo_701_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_702_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 45113 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_702 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 45113 = true := gap5_13_2_wo_702_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_703_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 47513 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_703 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 47513 = true := gap5_13_2_wo_703_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_704_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 49913 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_704 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 49913 = true := gap5_13_2_wo_704_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_705_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 52313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_705 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 1200 52313 = true := gap5_13_2_wo_705_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_706_pl : PLift (testOdd (walkStepPred 2 9 0 17159240475 34317268832) 957 54713 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_706 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 957 54713 = true := gap5_13_2_wo_706_pl.down

theorem gap5_13_2_wc_707 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 2400 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_695 gap5_13_2_wo_696

theorem gap5_13_2_wc_708 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 3600 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_707 gap5_13_2_wo_697

theorem gap5_13_2_wc_709 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 4800 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_708 gap5_13_2_wo_698

theorem gap5_13_2_wc_710 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 6000 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_709 gap5_13_2_wo_699

theorem gap5_13_2_wc_711 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 7200 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_710 gap5_13_2_wo_700

theorem gap5_13_2_wc_712 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 8400 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_711 gap5_13_2_wo_701

theorem gap5_13_2_wc_713 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 9600 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_712 gap5_13_2_wo_702

theorem gap5_13_2_wc_714 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 10800 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_713 gap5_13_2_wo_703

theorem gap5_13_2_wc_715 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 12000 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_714 gap5_13_2_wo_704

theorem gap5_13_2_wc_716 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 13200 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_715 gap5_13_2_wo_705

theorem gap5_13_2_wc_717 : testOdd (walkStepPred 2 9 0 17159240475 34317268832) 14157 28313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_716 gap5_13_2_wo_706

theorem gap5_13_2_wk_694 : walk 2 10 0 (1033+2) 17159240475 34317268832 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_717

theorem gap5_13_2_wh1_693 : (Nat.ble ((10^21-1)/1033+1) 17159240475 || walk 2 10 0 (1033+2) 17159240475 34317268832) = true := or_right_true gap5_13_2_wk_694

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_718_pl : PLift (powLoop 1033 ((10^21-1)/1033+1) (walk 2 10 0 (1033+2)) 29 17159240475 34317268832 33188848 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_718 : powLoop 1033 ((10^21-1)/1033+1) (walk 2 10 0 (1033+2)) 29 17159240475 34317268832 33188848 = true := gap5_13_2_wh2_718_pl.down

theorem gap5_13_2_wp1033_692 : powLoop 1033 ((10^21-1)/1033+1) (walk 2 10 0 (1033+2)) 30 16611075 33188848 33188848 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_693 gap5_13_2_wh2_718

theorem gap5_13_2_wo_691 : testOdd (walkStepPred 2 10 1 16611075 33188848) 1 1033 = true := testOdd_one (or_right_true gap5_13_2_wp1033_692)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_719_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 8 1035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_719 : testOdd (walkStepPred 2 10 1 16611075 33188848) 8 1035 = true := gap5_13_2_wo_719_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_724_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 19275 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_724 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 19275 = true := gap5_13_2_wo_724_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_725_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 21675 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_725 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 21675 = true := gap5_13_2_wo_725_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_726_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 24075 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_726 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 24075 = true := gap5_13_2_wo_726_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_727_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 26475 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_727 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 26475 = true := gap5_13_2_wo_727_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_728_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 28875 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_728 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 28875 = true := gap5_13_2_wo_728_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_729_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 31275 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_729 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 31275 = true := gap5_13_2_wo_729_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_730_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 33675 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_730 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 33675 = true := gap5_13_2_wo_730_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_731_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 36075 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_731 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 1200 36075 = true := gap5_13_2_wo_731_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_732_pl : PLift (testOdd (walkStepPred 2 9 0 17458239825 34914668096) 38 38475 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_732 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 38 38475 = true := gap5_13_2_wo_732_pl.down

theorem gap5_13_2_wc_733 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 2400 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_724 gap5_13_2_wo_725

theorem gap5_13_2_wc_734 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 3600 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_733 gap5_13_2_wo_726

theorem gap5_13_2_wc_735 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 4800 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_734 gap5_13_2_wo_727

theorem gap5_13_2_wc_736 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 6000 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_735 gap5_13_2_wo_728

theorem gap5_13_2_wc_737 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 7200 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_736 gap5_13_2_wo_729

theorem gap5_13_2_wc_738 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 8400 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_737 gap5_13_2_wo_730

theorem gap5_13_2_wc_739 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 9600 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_738 gap5_13_2_wo_731

theorem gap5_13_2_wc_740 : testOdd (walkStepPred 2 9 0 17458239825 34914668096) 9638 19275 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_739 gap5_13_2_wo_732

theorem gap5_13_2_wk_723 : walk 2 10 0 (1051+2) 17458239825 34914668096 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_740

theorem gap5_13_2_wh1_722 : (Nat.ble ((10^21-1)/1051+1) 17458239825 || walk 2 10 0 (1051+2) 17458239825 34914668096) = true := or_right_true gap5_13_2_wk_723

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_741_pl : PLift (powLoop 1051 ((10^21-1)/1051+1) (walk 2 10 0 (1051+2)) 29 17458239825 34914668096 33188848 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_741 : powLoop 1051 ((10^21-1)/1051+1) (walk 2 10 0 (1051+2)) 29 17458239825 34914668096 33188848 = true := gap5_13_2_wh2_741_pl.down

theorem gap5_13_2_wp1051_721 : powLoop 1051 ((10^21-1)/1051+1) (walk 2 10 0 (1051+2)) 30 16611075 33188848 33188848 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_722 gap5_13_2_wh2_741

theorem gap5_13_2_wo_720 : testOdd (walkStepPred 2 10 1 16611075 33188848) 1 1051 = true := testOdd_one (or_right_true gap5_13_2_wp1051_721)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_742_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 17 1053 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_742 : testOdd (walkStepPred 2 10 1 16611075 33188848) 17 1053 = true := gap5_13_2_wo_742_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_743_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 3 1087 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_743 : testOdd (walkStepPred 2 10 1 16611075 33188848) 3 1087 = true := gap5_13_2_wo_743_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_744_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 15 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_744 : testOdd (walkStepPred 2 10 1 16611075 33188848) 15 1093 = true := gap5_13_2_wo_744_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_745_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 39 1123 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_745 : testOdd (walkStepPred 2 10 1 16611075 33188848) 39 1123 = true := gap5_13_2_wo_745_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_746_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 51 1201 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_746 : testOdd (walkStepPred 2 10 1 16611075 33188848) 51 1201 = true := gap5_13_2_wo_746_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_747_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 84 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_747 : testOdd (walkStepPred 2 10 1 16611075 33188848) 84 1303 = true := gap5_13_2_wo_747_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_748_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 113 1471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_748 : testOdd (walkStepPred 2 10 1 16611075 33188848) 113 1471 = true := gap5_13_2_wo_748_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_749_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 127 1697 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_749 : testOdd (walkStepPred 2 10 1 16611075 33188848) 127 1697 = true := gap5_13_2_wo_749_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_750_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 93 1951 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_750 : testOdd (walkStepPred 2 10 1 16611075 33188848) 93 1951 = true := gap5_13_2_wo_750_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_751_pl : PLift (testOdd (walkStepPred 2 10 1 16611075 33188848) 429 2137 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_751 : testOdd (walkStepPred 2 10 1 16611075 33188848) 429 2137 = true := gap5_13_2_wo_751_pl.down

theorem gap5_13_2_wc_752 : testOdd (walkStepPred 2 10 1 16611075 33188848) 13 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_649 gap5_13_2_wo_650

theorem gap5_13_2_wc_753 : testOdd (walkStepPred 2 10 1 16611075 33188848) 18 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_752 gap5_13_2_wo_690

theorem gap5_13_2_wc_754 : testOdd (walkStepPred 2 10 1 16611075 33188848) 19 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_753 gap5_13_2_wo_691

theorem gap5_13_2_wc_755 : testOdd (walkStepPred 2 10 1 16611075 33188848) 27 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_754 gap5_13_2_wo_719

theorem gap5_13_2_wc_756 : testOdd (walkStepPred 2 10 1 16611075 33188848) 28 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_755 gap5_13_2_wo_720

theorem gap5_13_2_wc_757 : testOdd (walkStepPred 2 10 1 16611075 33188848) 45 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_756 gap5_13_2_wo_742

theorem gap5_13_2_wc_758 : testOdd (walkStepPred 2 10 1 16611075 33188848) 48 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_757 gap5_13_2_wo_743

theorem gap5_13_2_wc_759 : testOdd (walkStepPred 2 10 1 16611075 33188848) 63 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_758 gap5_13_2_wo_744

theorem gap5_13_2_wc_760 : testOdd (walkStepPred 2 10 1 16611075 33188848) 102 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_759 gap5_13_2_wo_745

theorem gap5_13_2_wc_761 : testOdd (walkStepPred 2 10 1 16611075 33188848) 153 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_760 gap5_13_2_wo_746

theorem gap5_13_2_wc_762 : testOdd (walkStepPred 2 10 1 16611075 33188848) 237 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_761 gap5_13_2_wo_747

theorem gap5_13_2_wc_763 : testOdd (walkStepPred 2 10 1 16611075 33188848) 350 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_762 gap5_13_2_wo_748

theorem gap5_13_2_wc_764 : testOdd (walkStepPred 2 10 1 16611075 33188848) 477 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_763 gap5_13_2_wo_749

theorem gap5_13_2_wc_765 : testOdd (walkStepPred 2 10 1 16611075 33188848) 570 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_764 gap5_13_2_wo_750

theorem gap5_13_2_wc_766 : testOdd (walkStepPred 2 10 1 16611075 33188848) 999 997 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_765 gap5_13_2_wo_751

theorem gap5_13_2_wk_648 : walk 2 11 1 (631+2) 16611075 33188848 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_766

theorem gap5_13_2_wh1_647 : (Nat.ble ((10^21-1)/631+1) 16611075 || walk 2 11 1 (631+2) 16611075 33188848) = true := or_right_true gap5_13_2_wk_648

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_767_pl : PLift (powLoop 631 ((10^21-1)/631+1) (walk 2 11 1 (631+2)) 29 16611075 33188848 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_767 : powLoop 631 ((10^21-1)/631+1) (walk 2 11 1 (631+2)) 29 16611075 33188848 52514 = true := gap5_13_2_wh2_767_pl.down

theorem gap5_13_2_wp631_646 : powLoop 631 ((10^21-1)/631+1) (walk 2 11 1 (631+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_647 gap5_13_2_wh2_767

theorem gap5_13_2_wo_645 : testOdd (walkStepPred 2 11 2 26325 52514) 1 631 = true := testOdd_one (or_right_true gap5_13_2_wp631_646)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_768_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 5 633 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_768 : testOdd (walkStepPred 2 11 2 26325 52514) 5 633 = true := gap5_13_2_wo_768_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_773_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 11 969 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_773 : testOdd (walkStepPred 2 10 1 16926975 33819016) 11 969 = true := gap5_13_2_wo_773_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_778_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 41907 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_778 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 41907 = true := gap5_13_2_wo_778_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_779_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 44307 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_779 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 44307 = true := gap5_13_2_wo_779_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_780_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 46707 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_780 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 46707 = true := gap5_13_2_wo_780_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_781_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 49107 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_781 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 49107 = true := gap5_13_2_wo_781_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_782_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 51507 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_782 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 51507 = true := gap5_13_2_wo_782_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_783_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 53907 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_783 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 53907 = true := gap5_13_2_wo_783_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_784_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 56307 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_784 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 56307 = true := gap5_13_2_wo_784_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_785_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 58707 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_785 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 58707 = true := gap5_13_2_wo_785_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_786_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 61107 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_786 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 61107 = true := gap5_13_2_wo_786_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_787_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 63507 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_787 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 63507 = true := gap5_13_2_wo_787_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_788_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 65907 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_788 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 65907 = true := gap5_13_2_wo_788_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_789_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 68307 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_789 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 68307 = true := gap5_13_2_wo_789_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_790_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 70707 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_790 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 70707 = true := gap5_13_2_wo_790_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_791_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 73107 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_791 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 73107 = true := gap5_13_2_wo_791_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_792_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 75507 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_792 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 75507 = true := gap5_13_2_wo_792_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_793_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 77907 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_793 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 77907 = true := gap5_13_2_wo_793_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_794_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 80307 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_794 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 1200 80307 = true := gap5_13_2_wo_794_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_795_pl : PLift (testOdd (walkStepPred 2 9 0 16774632225 33548463872) 554 82707 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_795 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 554 82707 = true := gap5_13_2_wo_795_pl.down

theorem gap5_13_2_wc_796 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 2400 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_778 gap5_13_2_wo_779

theorem gap5_13_2_wc_797 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 3600 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_796 gap5_13_2_wo_780

theorem gap5_13_2_wc_798 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 4800 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_797 gap5_13_2_wo_781

theorem gap5_13_2_wc_799 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 6000 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_798 gap5_13_2_wo_782

theorem gap5_13_2_wc_800 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 7200 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_799 gap5_13_2_wo_783

theorem gap5_13_2_wc_801 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 8400 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_800 gap5_13_2_wo_784

theorem gap5_13_2_wc_802 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 9600 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_801 gap5_13_2_wo_785

theorem gap5_13_2_wc_803 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 10800 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_802 gap5_13_2_wo_786

theorem gap5_13_2_wc_804 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 12000 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_803 gap5_13_2_wo_787

theorem gap5_13_2_wc_805 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 13200 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_804 gap5_13_2_wo_788

theorem gap5_13_2_wc_806 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 14400 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_805 gap5_13_2_wo_789

theorem gap5_13_2_wc_807 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 15600 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_806 gap5_13_2_wo_790

theorem gap5_13_2_wc_808 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 16800 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_807 gap5_13_2_wo_791

theorem gap5_13_2_wc_809 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 18000 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_808 gap5_13_2_wo_792

theorem gap5_13_2_wc_810 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 19200 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_809 gap5_13_2_wo_793

theorem gap5_13_2_wc_811 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 20400 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_810 gap5_13_2_wo_794

theorem gap5_13_2_wc_812 : testOdd (walkStepPred 2 9 0 16774632225 33548463872) 20954 41907 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_811 gap5_13_2_wo_795

theorem gap5_13_2_wk_777 : walk 2 10 0 (991+2) 16774632225 33548463872 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_812

theorem gap5_13_2_wh1_776 : (Nat.ble ((10^21-1)/991+1) 16774632225 || walk 2 10 0 (991+2) 16774632225 33548463872) = true := or_right_true gap5_13_2_wk_777

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_813_pl : PLift (powLoop 991 ((10^21-1)/991+1) (walk 2 10 0 (991+2)) 29 16774632225 33548463872 33819016 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_813 : powLoop 991 ((10^21-1)/991+1) (walk 2 10 0 (991+2)) 29 16774632225 33548463872 33819016 = true := gap5_13_2_wh2_813_pl.down

theorem gap5_13_2_wp991_775 : powLoop 991 ((10^21-1)/991+1) (walk 2 10 0 (991+2)) 30 16926975 33819016 33819016 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_776 gap5_13_2_wh2_813

theorem gap5_13_2_wo_774 : testOdd (walkStepPred 2 10 1 16926975 33819016) 1 991 = true := testOdd_one (or_right_true gap5_13_2_wp991_775)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_814_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 2 993 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_814 : testOdd (walkStepPred 2 10 1 16926975 33819016) 2 993 = true := gap5_13_2_wo_814_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_819_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 33413 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_819 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 33413 = true := gap5_13_2_wo_819_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_820_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 35813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_820 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 35813 = true := gap5_13_2_wo_820_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_821_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 38213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_821 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 38213 = true := gap5_13_2_wo_821_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_822_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 40613 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_822 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 40613 = true := gap5_13_2_wo_822_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_823_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 43013 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_823 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 43013 = true := gap5_13_2_wo_823_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_824_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 45413 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_824 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 45413 = true := gap5_13_2_wo_824_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_825_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 47813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_825 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 47813 = true := gap5_13_2_wo_825_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_826_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 50213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_826 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 50213 = true := gap5_13_2_wo_826_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_827_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 52613 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_827 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 52613 = true := gap5_13_2_wo_827_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_828_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 55013 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_828 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 55013 = true := gap5_13_2_wo_828_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_829_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 57413 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_829 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 57413 = true := gap5_13_2_wo_829_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_830_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 59813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_830 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 59813 = true := gap5_13_2_wo_830_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_831_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 62213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_831 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1200 62213 = true := gap5_13_2_wo_831_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_832_pl : PLift (testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1107 64613 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_832 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 1107 64613 = true := gap5_13_2_wo_832_pl.down

theorem gap5_13_2_wc_833 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 2400 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_819 gap5_13_2_wo_820

theorem gap5_13_2_wc_834 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 3600 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_833 gap5_13_2_wo_821

theorem gap5_13_2_wc_835 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 4800 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_834 gap5_13_2_wo_822

theorem gap5_13_2_wc_836 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 6000 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_835 gap5_13_2_wo_823

theorem gap5_13_2_wc_837 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 7200 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_836 gap5_13_2_wo_824

theorem gap5_13_2_wc_838 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 8400 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_837 gap5_13_2_wo_825

theorem gap5_13_2_wc_839 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 9600 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_838 gap5_13_2_wo_826

theorem gap5_13_2_wc_840 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 10800 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_839 gap5_13_2_wo_827

theorem gap5_13_2_wc_841 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 12000 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_840 gap5_13_2_wo_828

theorem gap5_13_2_wc_842 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 13200 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_841 gap5_13_2_wo_829

theorem gap5_13_2_wc_843 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 14400 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_842 gap5_13_2_wo_830

theorem gap5_13_2_wc_844 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 15600 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_843 gap5_13_2_wo_831

theorem gap5_13_2_wc_845 : testOdd (walkStepPred 2 9 0 16876194075 33751377968) 16707 33413 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_844 gap5_13_2_wo_832

theorem gap5_13_2_wk_818 : walk 2 10 0 (997+2) 16876194075 33751377968 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_845

theorem gap5_13_2_wh1_817 : (Nat.ble ((10^21-1)/997+1) 16876194075 || walk 2 10 0 (997+2) 16876194075 33751377968) = true := or_right_true gap5_13_2_wk_818

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_846_pl : PLift (powLoop 997 ((10^21-1)/997+1) (walk 2 10 0 (997+2)) 29 16876194075 33751377968 33819016 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_846 : powLoop 997 ((10^21-1)/997+1) (walk 2 10 0 (997+2)) 29 16876194075 33751377968 33819016 = true := gap5_13_2_wh2_846_pl.down

theorem gap5_13_2_wp997_816 : powLoop 997 ((10^21-1)/997+1) (walk 2 10 0 (997+2)) 30 16926975 33819016 33819016 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_817 gap5_13_2_wh2_846

theorem gap5_13_2_wo_815 : testOdd (walkStepPred 2 10 1 16926975 33819016) 1 997 = true := testOdd_one (or_right_true gap5_13_2_wp997_816)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_847_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 17 999 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_847 : testOdd (walkStepPred 2 10 1 16926975 33819016) 17 999 = true := gap5_13_2_wo_847_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_848_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 15 1033 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_848 : testOdd (walkStepPred 2 10 1 16926975 33819016) 15 1033 = true := gap5_13_2_wo_848_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_849_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 12 1063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_849 : testOdd (walkStepPred 2 10 1 16926975 33819016) 12 1063 = true := gap5_13_2_wo_849_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_850_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 33 1087 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_850 : testOdd (walkStepPred 2 10 1 16926975 33819016) 33 1087 = true := gap5_13_2_wo_850_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_851_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 30 1153 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_851 : testOdd (walkStepPred 2 10 1 16926975 33819016) 30 1153 = true := gap5_13_2_wo_851_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_852_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 57 1213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_852 : testOdd (walkStepPred 2 10 1 16926975 33819016) 57 1213 = true := gap5_13_2_wo_852_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_853_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 102 1327 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_853 : testOdd (walkStepPred 2 10 1 16926975 33819016) 102 1327 = true := gap5_13_2_wo_853_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_854_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 81 1531 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_854 : testOdd (walkStepPred 2 10 1 16926975 33819016) 81 1531 = true := gap5_13_2_wo_854_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_855_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 129 1693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_855 : testOdd (walkStepPred 2 10 1 16926975 33819016) 129 1693 = true := gap5_13_2_wo_855_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_856_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 210 1951 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_856 : testOdd (walkStepPred 2 10 1 16926975 33819016) 210 1951 = true := gap5_13_2_wo_856_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_857_pl : PLift (testOdd (walkStepPred 2 10 1 16926975 33819016) 270 2371 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_857 : testOdd (walkStepPred 2 10 1 16926975 33819016) 270 2371 = true := gap5_13_2_wo_857_pl.down

theorem gap5_13_2_wc_858 : testOdd (walkStepPred 2 10 1 16926975 33819016) 12 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_773 gap5_13_2_wo_774

theorem gap5_13_2_wc_859 : testOdd (walkStepPred 2 10 1 16926975 33819016) 14 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_858 gap5_13_2_wo_814

theorem gap5_13_2_wc_860 : testOdd (walkStepPred 2 10 1 16926975 33819016) 15 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_859 gap5_13_2_wo_815

theorem gap5_13_2_wc_861 : testOdd (walkStepPred 2 10 1 16926975 33819016) 32 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_860 gap5_13_2_wo_847

theorem gap5_13_2_wc_862 : testOdd (walkStepPred 2 10 1 16926975 33819016) 47 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_861 gap5_13_2_wo_848

theorem gap5_13_2_wc_863 : testOdd (walkStepPred 2 10 1 16926975 33819016) 59 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_862 gap5_13_2_wo_849

theorem gap5_13_2_wc_864 : testOdd (walkStepPred 2 10 1 16926975 33819016) 92 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_863 gap5_13_2_wo_850

theorem gap5_13_2_wc_865 : testOdd (walkStepPred 2 10 1 16926975 33819016) 122 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_864 gap5_13_2_wo_851

theorem gap5_13_2_wc_866 : testOdd (walkStepPred 2 10 1 16926975 33819016) 179 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_865 gap5_13_2_wo_852

theorem gap5_13_2_wc_867 : testOdd (walkStepPred 2 10 1 16926975 33819016) 281 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_866 gap5_13_2_wo_853

theorem gap5_13_2_wc_868 : testOdd (walkStepPred 2 10 1 16926975 33819016) 362 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_867 gap5_13_2_wo_854

theorem gap5_13_2_wc_869 : testOdd (walkStepPred 2 10 1 16926975 33819016) 491 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_868 gap5_13_2_wo_855

theorem gap5_13_2_wc_870 : testOdd (walkStepPred 2 10 1 16926975 33819016) 701 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_869 gap5_13_2_wo_856

theorem gap5_13_2_wc_871 : testOdd (walkStepPred 2 10 1 16926975 33819016) 971 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_870 gap5_13_2_wo_857

theorem gap5_13_2_wk_772 : walk 2 11 1 (643+2) 16926975 33819016 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_871

theorem gap5_13_2_wh1_771 : (Nat.ble ((10^21-1)/643+1) 16926975 || walk 2 11 1 (643+2) 16926975 33819016) = true := or_right_true gap5_13_2_wk_772

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_872_pl : PLift (powLoop 643 ((10^21-1)/643+1) (walk 2 11 1 (643+2)) 29 16926975 33819016 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_872 : powLoop 643 ((10^21-1)/643+1) (walk 2 11 1 (643+2)) 29 16926975 33819016 52514 = true := gap5_13_2_wh2_872_pl.down

theorem gap5_13_2_wp643_770 : powLoop 643 ((10^21-1)/643+1) (walk 2 11 1 (643+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_771 gap5_13_2_wh2_872

theorem gap5_13_2_wo_769 : testOdd (walkStepPred 2 11 2 26325 52514) 1 643 = true := testOdd_one (or_right_true gap5_13_2_wp643_770)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_873_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 8 645 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_873 : testOdd (walkStepPred 2 11 2 26325 52514) 8 645 = true := gap5_13_2_wo_873_pl.down

theorem gap5_13_2_wc_874 : testOdd (walkStepPred 2 11 2 26325 52514) 7 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_6 gap5_13_2_wo_7

theorem gap5_13_2_wc_875 : testOdd (walkStepPred 2 11 2 26325 52514) 15 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_874 gap5_13_2_wo_60

theorem gap5_13_2_wc_876 : testOdd (walkStepPred 2 11 2 26325 52514) 16 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_875 gap5_13_2_wo_61

theorem gap5_13_2_wc_877 : testOdd (walkStepPred 2 11 2 26325 52514) 18 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_876 gap5_13_2_wo_142

theorem gap5_13_2_wc_878 : testOdd (walkStepPred 2 11 2 26325 52514) 19 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_877 gap5_13_2_wo_143

theorem gap5_13_2_wc_879 : testOdd (walkStepPred 2 11 2 26325 52514) 33 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_878 gap5_13_2_wo_192

theorem gap5_13_2_wc_880 : testOdd (walkStepPred 2 11 2 26325 52514) 34 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_879 gap5_13_2_wo_193

theorem gap5_13_2_wc_881 : testOdd (walkStepPred 2 11 2 26325 52514) 45 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_880 gap5_13_2_wo_262

theorem gap5_13_2_wc_882 : testOdd (walkStepPred 2 11 2 26325 52514) 46 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_881 gap5_13_2_wo_263

theorem gap5_13_2_wc_883 : testOdd (walkStepPred 2 11 2 26325 52514) 48 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_882 gap5_13_2_wo_411

theorem gap5_13_2_wc_884 : testOdd (walkStepPred 2 11 2 26325 52514) 49 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_883 gap5_13_2_wo_412

theorem gap5_13_2_wc_885 : testOdd (walkStepPred 2 11 2 26325 52514) 51 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_884 gap5_13_2_wo_506

theorem gap5_13_2_wc_886 : testOdd (walkStepPred 2 11 2 26325 52514) 52 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_885 gap5_13_2_wo_507

theorem gap5_13_2_wc_887 : testOdd (walkStepPred 2 11 2 26325 52514) 60 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_886 gap5_13_2_wo_644

theorem gap5_13_2_wc_888 : testOdd (walkStepPred 2 11 2 26325 52514) 61 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_887 gap5_13_2_wo_645

theorem gap5_13_2_wc_889 : testOdd (walkStepPred 2 11 2 26325 52514) 66 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_888 gap5_13_2_wo_768

theorem gap5_13_2_wc_890 : testOdd (walkStepPred 2 11 2 26325 52514) 67 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_889 gap5_13_2_wo_769

theorem gap5_13_2_wc_891 : testOdd (walkStepPred 2 11 2 26325 52514) 75 511 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_890 gap5_13_2_wo_873

theorem gap5_13_2_w12_5 : walkCap 660 2 12 2 510 26325 52514 = true := walkCap_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_891

theorem gap5_13_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 26325 || (gapBody case5_13 2) 26325 52514) = true := or_right_true (or_right_true gap5_13_2_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_GL1h2_892_pl : PLift (powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 29 26325 52514 3751 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_GL1h2_892 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 29 26325 52514 3751 = true := gap5_13_2_GL1h2_892_pl.down

theorem gap5_13_2_GL1_3 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 30 2025 3751 3751 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_GL1h1_4 gap5_13_2_GL1h2_892

theorem gap5_13_2_GL0h1_2 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 2025 || (gapQ case5_13 2) 2025 3751) = true := or_right_true gap5_13_2_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_GL0h2_893_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 28 2025 3751 121 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_GL0h2_893 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 28 2025 3751 121 = true := gap5_13_2_GL0h2_893_pl.down

theorem gap5_13_2_gtop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 29 405 726 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_GL0h1_2 gap5_13_2_GL0h2_893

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro b q exp3 h5b hn7b hn11b h13b h25b hbg hsm hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 h5b hn7b hn11b h13b h25b hbg hsm bound odd abundant primitive card)
