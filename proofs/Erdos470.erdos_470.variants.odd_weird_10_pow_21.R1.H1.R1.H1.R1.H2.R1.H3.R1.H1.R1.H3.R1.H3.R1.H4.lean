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

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q^2+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 660 m s) 29 405 726 121

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q^2+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 660 m s) 29 405 726 121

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
  bootstrap (caseMinM C) (caseMult C) 8 660 m s

def bootQ (C : Case) (m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/(C.q^2)+1) m s (bootBody C)

def gapBody (_C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 660 m s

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
    bootstrap (caseMinM C) (caseMult C) 8 660 m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 660 m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^4*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ok1' : powLoop C.p ((10^21-1)/C.q^2+1) (fun m s => powers C.q ((10^21-1)/C.q^2+1) m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 660 m s) 29 (3^4 * C.p) (powerSum 3 4 * C.p + powerSum 3 4) (powerSum 3 4) = true := by
    have h0 := ok.1; unfold scanBoot at h0; rw [hp5] at h0 ⊢
    simpa [show (3^4 * 5 : ℕ) = 405 by decide, show powerSum 3 4 * 5 + powerSum 3 4 = 726 by decide, show powerSum 3 4 = 121 by decide] using h0
  have b₁ := powers2_sound pl hi2 (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok1'
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have ok2' : powLoop C.p ((10^21-1)/C.q^2+1) (fun m s => powers C.q ((10^21-1)/C.q^2+1) m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 660 m s) 29 (3^4 * C.p) (powerSum 3 4 * C.p + powerSum 3 4) (powerSum 3 4) = true := by
    have h0 := ok.2 z hz; unfold scanGap at h0; rw [hp5] at h0 ⊢
    simpa [show (3^4 * 5 : ℕ) = 405 by decide, show powerSum 3 4 * 5 + powerSum 3 4 = 726 by decide, show powerSum 3 4 = 121 by decide] using h0
  have g₁ := powers2_sound pl hi2 (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok2'
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (hp5 : C.p = 5) (hq13 : C.q = 13) (hi2 : 2 ≤ i) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits 660 ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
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
  have invLo : Prefix 660 m s := ⟨inv.1, fun p hp hd => lt_of_lt_of_le (inv.2 p hp hd) (by omega)⟩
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
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 4)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hq_eq : q = 13) (hi2 : 2 ≤ i) (ht_ge : 660 ≤ t) (rep : LastSingle ((t,e)::xs))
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
  have tlLo : TailFits 660 ((t,e)::xs) := ⟨ht_ge, tl.2⟩
  have r := apply_case hm hc pp qp pq (by simp [casesList] at mem; rw [mem]; rfl) (by simp [casesList] at mem; rw [mem]; rfl) hi2 ip jp tlLo rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 4) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (h13b : 13 ∣ b) (h25b : 25 ∣ b) (hbg : ∀ r ∈ b.primeFactors, 13 < r → 660 ≤ r)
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
  have ht_ge : 660 ≤ t := by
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
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq hi2 ht_ge single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed5_13_pl : PLift (Seeded case5_13) := ⟨
  start (g:=11) (k:=61) (n:=1494) (last:=27)
    (L:=[1, 3, 5, 9, 13, 15, 27]) (D:=[39, 45, 65, 81, 117, 135, 195, 351, 405]) (by decide +kernel)⟩
theorem seed5_13 : Seeded case5_13 := seed5_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_6_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 24 661 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_6 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 24 661 = true := boot5_13_bo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_7_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 21 709 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_7 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 21 709 = true := boot5_13_bo_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_8_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 29 751 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_8 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 29 751 = true := boot5_13_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_9_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 22 809 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_9 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 22 809 = true := boot5_13_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_10_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 853 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_10 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 27 853 = true := boot5_13_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_11_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 32 907 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_11 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 32 907 = true := boot5_13_bo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_12_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 31 971 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_12 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 31 971 = true := boot5_13_bo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_13_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 35 1033 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_13 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 35 1033 = true := boot5_13_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_14_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 55 1103 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_14 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 55 1103 = true := boot5_13_bo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 47 1213 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_15 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 47 1213 = true := boot5_13_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 88 1307 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_16 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 88 1307 = true := boot5_13_bo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_17_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 129 1483 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_17 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 129 1483 = true := boot5_13_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_bo_18_pl : PLift (testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 100 1741 = true) := ⟨by decide +kernel⟩
theorem boot5_13_bo_18 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 100 1741 = true := boot5_13_bo_18_pl.down

theorem boot5_13_bc_19 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 45 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bo_6 boot5_13_bo_7

theorem boot5_13_bc_20 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 74 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_19 boot5_13_bo_8

theorem boot5_13_bc_21 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 96 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_20 boot5_13_bo_9

theorem boot5_13_bc_22 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 123 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_21 boot5_13_bo_10

theorem boot5_13_bc_23 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 155 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_22 boot5_13_bo_11

theorem boot5_13_bc_24 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 186 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_23 boot5_13_bo_12

theorem boot5_13_bc_25 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 221 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_24 boot5_13_bo_13

theorem boot5_13_bc_26 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 276 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_25 boot5_13_bo_14

theorem boot5_13_bc_27 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 323 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_26 boot5_13_bo_15

theorem boot5_13_bc_28 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 411 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_27 boot5_13_bo_16

theorem boot5_13_bc_29 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 540 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_28 boot5_13_bo_17

theorem boot5_13_bc_30 : testOdd (bootStepPred (caseMinM case5_13) (caseMult case5_13) 7 26325 52514) 640 661 = true := testOdd_split_eq (by decide) (by decide) boot5_13_bc_29 boot5_13_bo_18

theorem boot5_13_b8_5 : bootstrap (caseMinM case5_13) (caseMult case5_13) 8 660 26325 52514 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_13_bc_30

theorem boot5_13_BL1h1_4 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 26325 || (bootBody case5_13) 26325 52514) = true := or_right_true boot5_13_b8_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_BL1h2_31_pl : PLift (powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 29 26325 52514 3751 = true) := ⟨by decide +kernel⟩
theorem boot5_13_BL1h2_31 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 29 26325 52514 3751 = true := boot5_13_BL1h2_31_pl.down

theorem boot5_13_BL1_3 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (bootBody case5_13) 30 2025 3751 3751 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_BL1h1_4 boot5_13_BL1h2_31

theorem boot5_13_BL0h1_2 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 2025 || (bootQ case5_13) 2025 3751) = true := or_right_true boot5_13_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_13_BL0h2_32_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 28 2025 3751 121 = true) := ⟨by decide +kernel⟩
theorem boot5_13_BL0h2_32 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 28 2025 3751 121 = true := boot5_13_BL0h2_32_pl.down

theorem boot5_13_btop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (bootQ case5_13) 29 405 726 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_13_BL0h1_2 boot5_13_BL0h2_32

theorem boot5_13 : scanBoot case5_13 = true := boot5_13_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_10_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 3 931 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_10 : testOdd (walkStepPred 2 10 1 17400825 34764268) 3 931 = true := gap5_13_2_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_15_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 124147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_15 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 124147 = true := gap5_13_2_wo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_16_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 126547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_16 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 126547 = true := gap5_13_2_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_17_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 128947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_17 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 128947 = true := gap5_13_2_wo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_18_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 131347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_18 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 131347 = true := gap5_13_2_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_19_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 133747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_19 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 133747 = true := gap5_13_2_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_20_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 136147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_20 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 136147 = true := gap5_13_2_wo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_21_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 138547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_21 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 138547 = true := gap5_13_2_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_22_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 140947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_22 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 140947 = true := gap5_13_2_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_23_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 143347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_23 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 143347 = true := gap5_13_2_wo_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_24_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 145747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_24 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 145747 = true := gap5_13_2_wo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_25_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 148147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_25 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 148147 = true := gap5_13_2_wo_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_26_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 150547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_26 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 150547 = true := gap5_13_2_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_27_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 152947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_27 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 152947 = true := gap5_13_2_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_28_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 155347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_28 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 155347 = true := gap5_13_2_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_29_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 157747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_29 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 157747 = true := gap5_13_2_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_30_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 160147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_30 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 160147 = true := gap5_13_2_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_31_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 162547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_31 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 162547 = true := gap5_13_2_wo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_32_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 164947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_32 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 164947 = true := gap5_13_2_wo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_33_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 167347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_33 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 167347 = true := gap5_13_2_wo_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_34_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 169747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_34 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 169747 = true := gap5_13_2_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_35_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 172147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_35 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 172147 = true := gap5_13_2_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_36_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 174547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_36 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 174547 = true := gap5_13_2_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_37_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 176947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_37 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 176947 = true := gap5_13_2_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_38_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 179347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_38 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 179347 = true := gap5_13_2_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_39_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 181747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_39 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 181747 = true := gap5_13_2_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_40_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 184147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_40 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 184147 = true := gap5_13_2_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_41_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 186547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_41 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 186547 = true := gap5_13_2_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_42_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 188947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_42 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 188947 = true := gap5_13_2_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_43_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 191347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_43 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 191347 = true := gap5_13_2_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_44_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 193747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_44 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 193747 = true := gap5_13_2_wo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_45_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 196147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_45 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 196147 = true := gap5_13_2_wo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_46_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 198547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_46 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 198547 = true := gap5_13_2_wo_46_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_47_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 200947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_47 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 200947 = true := gap5_13_2_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_48_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 203347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_48 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 203347 = true := gap5_13_2_wo_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_49_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 205747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_49 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 205747 = true := gap5_13_2_wo_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_50_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 208147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_50 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 208147 = true := gap5_13_2_wo_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_51_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 210547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_51 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 210547 = true := gap5_13_2_wo_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_52_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 212947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_52 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 212947 = true := gap5_13_2_wo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_53_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 215347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_53 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 215347 = true := gap5_13_2_wo_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_54_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 217747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_54 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 217747 = true := gap5_13_2_wo_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_55_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 220147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_55 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 220147 = true := gap5_13_2_wo_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_56_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 222547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_56 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 222547 = true := gap5_13_2_wo_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_57_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 224947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_57 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 224947 = true := gap5_13_2_wo_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_58_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 227347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_58 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 227347 = true := gap5_13_2_wo_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_59_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 229747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_59 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 229747 = true := gap5_13_2_wo_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_60_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 232147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_60 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 232147 = true := gap5_13_2_wo_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_61_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 234547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_61 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 234547 = true := gap5_13_2_wo_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_62_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 236947 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_62 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 236947 = true := gap5_13_2_wo_62_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_63_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 239347 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_63 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 239347 = true := gap5_13_2_wo_63_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_64_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 241747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_64 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 241747 = true := gap5_13_2_wo_64_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_65_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 244147 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_65 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 1200 244147 = true := gap5_13_2_wo_65_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_66_pl : PLift (testOdd (walkStepPred 2 9 0 16304573025 32608883384) 874 246547 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_66 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 874 246547 = true := gap5_13_2_wo_66_pl.down

theorem gap5_13_2_wc_67 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 2400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_15 gap5_13_2_wo_16

theorem gap5_13_2_wc_68 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 3600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_67 gap5_13_2_wo_17

theorem gap5_13_2_wc_69 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 4800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_68 gap5_13_2_wo_18

theorem gap5_13_2_wc_70 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 6000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_69 gap5_13_2_wo_19

theorem gap5_13_2_wc_71 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 7200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_70 gap5_13_2_wo_20

theorem gap5_13_2_wc_72 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 8400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_71 gap5_13_2_wo_21

theorem gap5_13_2_wc_73 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 9600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_72 gap5_13_2_wo_22

theorem gap5_13_2_wc_74 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 10800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_73 gap5_13_2_wo_23

theorem gap5_13_2_wc_75 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 12000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_74 gap5_13_2_wo_24

theorem gap5_13_2_wc_76 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 13200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_75 gap5_13_2_wo_25

theorem gap5_13_2_wc_77 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 14400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_76 gap5_13_2_wo_26

theorem gap5_13_2_wc_78 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 15600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_77 gap5_13_2_wo_27

theorem gap5_13_2_wc_79 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 16800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_78 gap5_13_2_wo_28

theorem gap5_13_2_wc_80 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 18000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_79 gap5_13_2_wo_29

theorem gap5_13_2_wc_81 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 19200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_80 gap5_13_2_wo_30

theorem gap5_13_2_wc_82 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 20400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_81 gap5_13_2_wo_31

theorem gap5_13_2_wc_83 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 21600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_82 gap5_13_2_wo_32

theorem gap5_13_2_wc_84 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 22800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_83 gap5_13_2_wo_33

theorem gap5_13_2_wc_85 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 24000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_84 gap5_13_2_wo_34

theorem gap5_13_2_wc_86 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 25200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_85 gap5_13_2_wo_35

theorem gap5_13_2_wc_87 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 26400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_86 gap5_13_2_wo_36

theorem gap5_13_2_wc_88 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 27600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_87 gap5_13_2_wo_37

theorem gap5_13_2_wc_89 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 28800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_88 gap5_13_2_wo_38

theorem gap5_13_2_wc_90 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 30000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_89 gap5_13_2_wo_39

theorem gap5_13_2_wc_91 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 31200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_90 gap5_13_2_wo_40

theorem gap5_13_2_wc_92 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 32400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_91 gap5_13_2_wo_41

theorem gap5_13_2_wc_93 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 33600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_92 gap5_13_2_wo_42

theorem gap5_13_2_wc_94 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 34800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_93 gap5_13_2_wo_43

theorem gap5_13_2_wc_95 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 36000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_94 gap5_13_2_wo_44

theorem gap5_13_2_wc_96 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 37200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_95 gap5_13_2_wo_45

theorem gap5_13_2_wc_97 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 38400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_96 gap5_13_2_wo_46

theorem gap5_13_2_wc_98 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 39600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_97 gap5_13_2_wo_47

theorem gap5_13_2_wc_99 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 40800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_98 gap5_13_2_wo_48

theorem gap5_13_2_wc_100 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 42000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_99 gap5_13_2_wo_49

theorem gap5_13_2_wc_101 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 43200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_100 gap5_13_2_wo_50

theorem gap5_13_2_wc_102 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 44400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_101 gap5_13_2_wo_51

theorem gap5_13_2_wc_103 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 45600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_102 gap5_13_2_wo_52

theorem gap5_13_2_wc_104 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 46800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_103 gap5_13_2_wo_53

theorem gap5_13_2_wc_105 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 48000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_104 gap5_13_2_wo_54

theorem gap5_13_2_wc_106 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 49200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_105 gap5_13_2_wo_55

theorem gap5_13_2_wc_107 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 50400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_106 gap5_13_2_wo_56

theorem gap5_13_2_wc_108 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 51600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_107 gap5_13_2_wo_57

theorem gap5_13_2_wc_109 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 52800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_108 gap5_13_2_wo_58

theorem gap5_13_2_wc_110 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 54000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_109 gap5_13_2_wo_59

theorem gap5_13_2_wc_111 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 55200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_110 gap5_13_2_wo_60

theorem gap5_13_2_wc_112 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 56400 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_111 gap5_13_2_wo_61

theorem gap5_13_2_wc_113 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 57600 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_112 gap5_13_2_wo_62

theorem gap5_13_2_wc_114 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 58800 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_113 gap5_13_2_wo_63

theorem gap5_13_2_wc_115 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 60000 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_114 gap5_13_2_wo_64

theorem gap5_13_2_wc_116 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 61200 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_115 gap5_13_2_wo_65

theorem gap5_13_2_wc_117 : testOdd (walkStepPred 2 9 0 16304573025 32608883384) 62074 124147 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_116 gap5_13_2_wo_66

theorem gap5_13_2_wk_14 : walk 2 10 0 (937+2) 16304573025 32608883384 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_117

theorem gap5_13_2_wh1_13 : (Nat.ble ((10^21-1)/937+1) 16304573025 || walk 2 10 0 (937+2) 16304573025 32608883384) = true := or_right_true gap5_13_2_wk_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_118_pl : PLift (powLoop 937 ((10^21-1)/937+1) (walk 2 10 0 (937+2)) 29 16304573025 32608883384 34764268 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_118 : powLoop 937 ((10^21-1)/937+1) (walk 2 10 0 (937+2)) 29 16304573025 32608883384 34764268 = true := gap5_13_2_wh2_118_pl.down

theorem gap5_13_2_wp937_12 : powLoop 937 ((10^21-1)/937+1) (walk 2 10 0 (937+2)) 30 17400825 34764268 34764268 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_13 gap5_13_2_wh2_118

theorem gap5_13_2_wo_11 : testOdd (walkStepPred 2 10 1 17400825 34764268) 1 937 = true := testOdd_one (or_right_true gap5_13_2_wp937_12)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_119_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 14 939 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_119 : testOdd (walkStepPred 2 10 1 17400825 34764268) 14 939 = true := gap5_13_2_wo_119_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_124_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 24313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_124 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 24313 = true := gap5_13_2_wo_124_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_125_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 26713 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_125 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 26713 = true := gap5_13_2_wo_125_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_126_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 29113 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_126 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 29113 = true := gap5_13_2_wo_126_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_127_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 31513 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_127 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 31513 = true := gap5_13_2_wo_127_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_128_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 33913 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_128 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 33913 = true := gap5_13_2_wo_128_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_129_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 36313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_129 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 36313 = true := gap5_13_2_wo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_130_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 38713 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_130 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 38713 = true := gap5_13_2_wo_130_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_131_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 41113 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_131 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 41113 = true := gap5_13_2_wo_131_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_132_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 43513 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_132 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 43513 = true := gap5_13_2_wo_132_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_133_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 45913 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_133 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 1200 45913 = true := gap5_13_2_wo_133_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_134_pl : PLift (testOdd (walkStepPred 2 9 0 16826597775 33651811424) 158 48313 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_134 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 158 48313 = true := gap5_13_2_wo_134_pl.down

theorem gap5_13_2_wc_135 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 2400 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_124 gap5_13_2_wo_125

theorem gap5_13_2_wc_136 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 3600 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_135 gap5_13_2_wo_126

theorem gap5_13_2_wc_137 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 4800 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_136 gap5_13_2_wo_127

theorem gap5_13_2_wc_138 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 6000 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_137 gap5_13_2_wo_128

theorem gap5_13_2_wc_139 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 7200 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_138 gap5_13_2_wo_129

theorem gap5_13_2_wc_140 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 8400 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_139 gap5_13_2_wo_130

theorem gap5_13_2_wc_141 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 9600 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_140 gap5_13_2_wo_131

theorem gap5_13_2_wc_142 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 10800 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_141 gap5_13_2_wo_132

theorem gap5_13_2_wc_143 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 12000 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_142 gap5_13_2_wo_133

theorem gap5_13_2_wc_144 : testOdd (walkStepPred 2 9 0 16826597775 33651811424) 12158 24313 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_143 gap5_13_2_wo_134

theorem gap5_13_2_wk_123 : walk 2 10 0 (967+2) 16826597775 33651811424 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_144

theorem gap5_13_2_wh1_122 : (Nat.ble ((10^21-1)/967+1) 16826597775 || walk 2 10 0 (967+2) 16826597775 33651811424) = true := or_right_true gap5_13_2_wk_123

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_145_pl : PLift (powLoop 967 ((10^21-1)/967+1) (walk 2 10 0 (967+2)) 29 16826597775 33651811424 34764268 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_145 : powLoop 967 ((10^21-1)/967+1) (walk 2 10 0 (967+2)) 29 16826597775 33651811424 34764268 = true := gap5_13_2_wh2_145_pl.down

theorem gap5_13_2_wp967_121 : powLoop 967 ((10^21-1)/967+1) (walk 2 10 0 (967+2)) 30 17400825 34764268 34764268 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_122 gap5_13_2_wh2_145

theorem gap5_13_2_wo_120 : testOdd (walkStepPred 2 10 1 17400825 34764268) 1 967 = true := testOdd_one (or_right_true gap5_13_2_wp967_121)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_146_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 14 969 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_146 : testOdd (walkStepPred 2 10 1 17400825 34764268) 14 969 = true := gap5_13_2_wo_146_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_147_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 12 997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_147 : testOdd (walkStepPred 2 10 1 17400825 34764268) 12 997 = true := gap5_13_2_wo_147_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_148_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 6 1021 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_148 : testOdd (walkStepPred 2 10 1 17400825 34764268) 6 1021 = true := gap5_13_2_wo_148_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_149_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 15 1033 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_149 : testOdd (walkStepPred 2 10 1 17400825 34764268) 15 1033 = true := gap5_13_2_wo_149_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_150_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 15 1063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_150 : testOdd (walkStepPred 2 10 1 17400825 34764268) 15 1063 = true := gap5_13_2_wo_150_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_151_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 60 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_151 : testOdd (walkStepPred 2 10 1 17400825 34764268) 60 1093 = true := gap5_13_2_wo_151_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_152_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 42 1213 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_152 : testOdd (walkStepPred 2 10 1 17400825 34764268) 42 1213 = true := gap5_13_2_wo_152_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_153_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 117 1297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_153 : testOdd (walkStepPred 2 10 1 17400825 34764268) 117 1297 = true := gap5_13_2_wo_153_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_154_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 108 1531 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_154 : testOdd (walkStepPred 2 10 1 17400825 34764268) 108 1531 = true := gap5_13_2_wo_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_155_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 318 1747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_155 : testOdd (walkStepPred 2 10 1 17400825 34764268) 318 1747 = true := gap5_13_2_wo_155_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_156_pl : PLift (testOdd (walkStepPred 2 10 1 17400825 34764268) 205 2383 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_156 : testOdd (walkStepPred 2 10 1 17400825 34764268) 205 2383 = true := gap5_13_2_wo_156_pl.down

theorem gap5_13_2_wc_157 : testOdd (walkStepPred 2 10 1 17400825 34764268) 4 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_10 gap5_13_2_wo_11

theorem gap5_13_2_wc_158 : testOdd (walkStepPred 2 10 1 17400825 34764268) 18 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_157 gap5_13_2_wo_119

theorem gap5_13_2_wc_159 : testOdd (walkStepPred 2 10 1 17400825 34764268) 19 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_158 gap5_13_2_wo_120

theorem gap5_13_2_wc_160 : testOdd (walkStepPred 2 10 1 17400825 34764268) 33 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_159 gap5_13_2_wo_146

theorem gap5_13_2_wc_161 : testOdd (walkStepPred 2 10 1 17400825 34764268) 45 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_160 gap5_13_2_wo_147

theorem gap5_13_2_wc_162 : testOdd (walkStepPred 2 10 1 17400825 34764268) 51 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_161 gap5_13_2_wo_148

theorem gap5_13_2_wc_163 : testOdd (walkStepPred 2 10 1 17400825 34764268) 66 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_162 gap5_13_2_wo_149

theorem gap5_13_2_wc_164 : testOdd (walkStepPred 2 10 1 17400825 34764268) 81 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_163 gap5_13_2_wo_150

theorem gap5_13_2_wc_165 : testOdd (walkStepPred 2 10 1 17400825 34764268) 141 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_164 gap5_13_2_wo_151

theorem gap5_13_2_wc_166 : testOdd (walkStepPred 2 10 1 17400825 34764268) 183 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_165 gap5_13_2_wo_152

theorem gap5_13_2_wc_167 : testOdd (walkStepPred 2 10 1 17400825 34764268) 300 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_166 gap5_13_2_wo_153

theorem gap5_13_2_wc_168 : testOdd (walkStepPred 2 10 1 17400825 34764268) 408 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_167 gap5_13_2_wo_154

theorem gap5_13_2_wc_169 : testOdd (walkStepPred 2 10 1 17400825 34764268) 726 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_168 gap5_13_2_wo_155

theorem gap5_13_2_wc_170 : testOdd (walkStepPred 2 10 1 17400825 34764268) 931 931 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_169 gap5_13_2_wo_156

theorem gap5_13_2_wk_9 : walk 2 11 1 (661+2) 17400825 34764268 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_170

theorem gap5_13_2_wh1_8 : (Nat.ble ((10^21-1)/661+1) 17400825 || walk 2 11 1 (661+2) 17400825 34764268) = true := or_right_true gap5_13_2_wk_9

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_171_pl : PLift (powLoop 661 ((10^21-1)/661+1) (walk 2 11 1 (661+2)) 29 17400825 34764268 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_171 : powLoop 661 ((10^21-1)/661+1) (walk 2 11 1 (661+2)) 29 17400825 34764268 52514 = true := gap5_13_2_wh2_171_pl.down

theorem gap5_13_2_wp661_7 : powLoop 661 ((10^21-1)/661+1) (walk 2 11 1 (661+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_8 gap5_13_2_wh2_171

theorem gap5_13_2_wo_6 : testOdd (walkStepPred 2 11 2 26325 52514) 1 661 = true := testOdd_one (or_right_true gap5_13_2_wp661_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_172_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 5 663 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_172 : testOdd (walkStepPred 2 11 2 26325 52514) 5 663 = true := gap5_13_2_wo_172_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_177_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 14 909 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_177 : testOdd (walkStepPred 2 10 1 17716725 35394436) 14 909 = true := gap5_13_2_wo_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_182_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 28581 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_182 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 28581 = true := gap5_13_2_wo_182_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_183_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 30981 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_183 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 30981 = true := gap5_13_2_wo_183_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_184_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 33381 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_184 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 33381 = true := gap5_13_2_wo_184_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_185_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 35781 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_185 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 35781 = true := gap5_13_2_wo_185_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_186_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 38181 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_186 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 38181 = true := gap5_13_2_wo_186_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_187_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 40581 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_187 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 40581 = true := gap5_13_2_wo_187_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_188_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 42981 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_188 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 42981 = true := gap5_13_2_wo_188_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_189_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 45381 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_189 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 45381 = true := gap5_13_2_wo_189_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_190_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 47781 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_190 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 47781 = true := gap5_13_2_wo_190_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_191_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 50181 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_191 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 50181 = true := gap5_13_2_wo_191_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_192_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 52581 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_192 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1200 52581 = true := gap5_13_2_wo_192_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_193_pl : PLift (testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1091 54981 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_193 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 1091 54981 = true := gap5_13_2_wo_193_pl.down

theorem gap5_13_2_wc_194 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 2400 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_182 gap5_13_2_wo_183

theorem gap5_13_2_wc_195 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 3600 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_194 gap5_13_2_wo_184

theorem gap5_13_2_wc_196 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 4800 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_195 gap5_13_2_wo_185

theorem gap5_13_2_wc_197 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 6000 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_196 gap5_13_2_wo_186

theorem gap5_13_2_wc_198 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 7200 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_197 gap5_13_2_wo_187

theorem gap5_13_2_wc_199 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 8400 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_198 gap5_13_2_wo_188

theorem gap5_13_2_wc_200 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 9600 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_199 gap5_13_2_wo_189

theorem gap5_13_2_wc_201 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 10800 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_200 gap5_13_2_wo_190

theorem gap5_13_2_wc_202 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 12000 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_201 gap5_13_2_wo_191

theorem gap5_13_2_wc_203 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 13200 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_202 gap5_13_2_wo_192

theorem gap5_13_2_wc_204 : testOdd (walkStepPred 2 9 0 16600571325 33199980968) 14291 28581 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_203 gap5_13_2_wo_193

theorem gap5_13_2_wk_181 : walk 2 10 0 (937+2) 16600571325 33199980968 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_204

theorem gap5_13_2_wh1_180 : (Nat.ble ((10^21-1)/937+1) 16600571325 || walk 2 10 0 (937+2) 16600571325 33199980968) = true := or_right_true gap5_13_2_wk_181

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_205_pl : PLift (powLoop 937 ((10^21-1)/937+1) (walk 2 10 0 (937+2)) 29 16600571325 33199980968 35394436 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_205 : powLoop 937 ((10^21-1)/937+1) (walk 2 10 0 (937+2)) 29 16600571325 33199980968 35394436 = true := gap5_13_2_wh2_205_pl.down

theorem gap5_13_2_wp937_179 : powLoop 937 ((10^21-1)/937+1) (walk 2 10 0 (937+2)) 30 17716725 35394436 35394436 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_180 gap5_13_2_wh2_205

theorem gap5_13_2_wo_178 : testOdd (walkStepPred 2 10 1 17716725 35394436) 1 937 = true := testOdd_one (or_right_true gap5_13_2_wp937_179)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_206_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 26 939 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_206 : testOdd (walkStepPred 2 10 1 17716725 35394436) 26 939 = true := gap5_13_2_wo_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_207_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 3 991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_207 : testOdd (walkStepPred 2 10 1 17716725 35394436) 3 991 = true := gap5_13_2_wo_207_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_208_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 48 997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_208 : testOdd (walkStepPred 2 10 1 17716725 35394436) 48 997 = true := gap5_13_2_wo_208_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_209_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 54 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_209 : testOdd (walkStepPred 2 10 1 17716725 35394436) 54 1093 = true := gap5_13_2_wo_209_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_210_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 123 1201 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_210 : testOdd (walkStepPred 2 10 1 17716725 35394436) 123 1201 = true := gap5_13_2_wo_210_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_211_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 92 1447 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_211 : testOdd (walkStepPred 2 10 1 17716725 35394436) 92 1447 = true := gap5_13_2_wo_211_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_212_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 310 1631 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_212 : testOdd (walkStepPred 2 10 1 17716725 35394436) 310 1631 = true := gap5_13_2_wo_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_213_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 684 2251 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_213 : testOdd (walkStepPred 2 10 1 17716725 35394436) 684 2251 = true := gap5_13_2_wo_213_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_214_pl : PLift (testOdd (walkStepPred 2 10 1 17716725 35394436) 9 3619 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_214 : testOdd (walkStepPred 2 10 1 17716725 35394436) 9 3619 = true := gap5_13_2_wo_214_pl.down

theorem gap5_13_2_wc_215 : testOdd (walkStepPred 2 10 1 17716725 35394436) 15 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_177 gap5_13_2_wo_178

theorem gap5_13_2_wc_216 : testOdd (walkStepPred 2 10 1 17716725 35394436) 41 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_215 gap5_13_2_wo_206

theorem gap5_13_2_wc_217 : testOdd (walkStepPred 2 10 1 17716725 35394436) 44 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_216 gap5_13_2_wo_207

theorem gap5_13_2_wc_218 : testOdd (walkStepPred 2 10 1 17716725 35394436) 92 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_217 gap5_13_2_wo_208

theorem gap5_13_2_wc_219 : testOdd (walkStepPred 2 10 1 17716725 35394436) 146 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_218 gap5_13_2_wo_209

theorem gap5_13_2_wc_220 : testOdd (walkStepPred 2 10 1 17716725 35394436) 269 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_219 gap5_13_2_wo_210

theorem gap5_13_2_wc_221 : testOdd (walkStepPred 2 10 1 17716725 35394436) 361 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_220 gap5_13_2_wo_211

theorem gap5_13_2_wc_222 : testOdd (walkStepPred 2 10 1 17716725 35394436) 671 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_221 gap5_13_2_wo_212

theorem gap5_13_2_wc_223 : testOdd (walkStepPred 2 10 1 17716725 35394436) 1355 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_222 gap5_13_2_wo_213

theorem gap5_13_2_wc_224 : testOdd (walkStepPred 2 10 1 17716725 35394436) 1364 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_223 gap5_13_2_wo_214

theorem gap5_13_2_wk_176 : walk 2 11 1 (673+2) 17716725 35394436 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_224

theorem gap5_13_2_wh1_175 : (Nat.ble ((10^21-1)/673+1) 17716725 || walk 2 11 1 (673+2) 17716725 35394436) = true := or_right_true gap5_13_2_wk_176

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_225_pl : PLift (powLoop 673 ((10^21-1)/673+1) (walk 2 11 1 (673+2)) 29 17716725 35394436 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_225 : powLoop 673 ((10^21-1)/673+1) (walk 2 11 1 (673+2)) 29 17716725 35394436 52514 = true := gap5_13_2_wh2_225_pl.down

theorem gap5_13_2_wp673_174 : powLoop 673 ((10^21-1)/673+1) (walk 2 11 1 (673+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_175 gap5_13_2_wh2_225

theorem gap5_13_2_wo_173 : testOdd (walkStepPred 2 11 2 26325 52514) 1 673 = true := testOdd_one (or_right_true gap5_13_2_wp673_174)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_226_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 8 675 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_226 : testOdd (walkStepPred 2 11 2 26325 52514) 8 675 = true := gap5_13_2_wo_226_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_231_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 15 877 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_231 : testOdd (walkStepPred 2 10 1 18190575 36339688) 15 877 = true := gap5_13_2_wo_231_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_236_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 26057 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_236 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 26057 = true := gap5_13_2_wo_236_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_237_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 28457 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_237 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 28457 = true := gap5_13_2_wo_237_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_238_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 30857 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_238 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 30857 = true := gap5_13_2_wo_238_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_239_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 33257 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_239 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 33257 = true := gap5_13_2_wo_239_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_240_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 35657 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_240 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 35657 = true := gap5_13_2_wo_240_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_241_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 38057 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_241 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 38057 = true := gap5_13_2_wo_241_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_242_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 40457 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_242 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 40457 = true := gap5_13_2_wo_242_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_243_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 42857 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_243 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 42857 = true := gap5_13_2_wo_243_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_244_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 45257 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_244 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 45257 = true := gap5_13_2_wo_244_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_245_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 47657 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_245 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1200 47657 = true := gap5_13_2_wo_245_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_246_pl : PLift (testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1030 50057 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_246 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 1030 50057 = true := gap5_13_2_wo_246_pl.down

theorem gap5_13_2_wc_247 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 2400 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_236 gap5_13_2_wo_237

theorem gap5_13_2_wc_248 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 3600 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_247 gap5_13_2_wo_238

theorem gap5_13_2_wc_249 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 4800 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_248 gap5_13_2_wo_239

theorem gap5_13_2_wc_250 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 6000 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_249 gap5_13_2_wo_240

theorem gap5_13_2_wc_251 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 7200 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_250 gap5_13_2_wo_241

theorem gap5_13_2_wc_252 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 8400 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_251 gap5_13_2_wo_242

theorem gap5_13_2_wc_253 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 9600 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_252 gap5_13_2_wo_243

theorem gap5_13_2_wc_254 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 10800 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_253 gap5_13_2_wo_244

theorem gap5_13_2_wc_255 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 12000 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_254 gap5_13_2_wo_245

theorem gap5_13_2_wc_256 : testOdd (walkStepPred 2 9 0 16498851525 32996436704) 13030 26057 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_255 gap5_13_2_wo_246

theorem gap5_13_2_wk_235 : walk 2 10 0 (907+2) 16498851525 32996436704 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_256

theorem gap5_13_2_wh1_234 : (Nat.ble ((10^21-1)/907+1) 16498851525 || walk 2 10 0 (907+2) 16498851525 32996436704) = true := or_right_true gap5_13_2_wk_235

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_257_pl : PLift (powLoop 907 ((10^21-1)/907+1) (walk 2 10 0 (907+2)) 29 16498851525 32996436704 36339688 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_257 : powLoop 907 ((10^21-1)/907+1) (walk 2 10 0 (907+2)) 29 16498851525 32996436704 36339688 = true := gap5_13_2_wh2_257_pl.down

theorem gap5_13_2_wp907_233 : powLoop 907 ((10^21-1)/907+1) (walk 2 10 0 (907+2)) 30 18190575 36339688 36339688 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_234 gap5_13_2_wh2_257

theorem gap5_13_2_wo_232 : testOdd (walkStepPred 2 10 1 18190575 36339688) 1 907 = true := testOdd_one (or_right_true gap5_13_2_wp907_233)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_258_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 41 909 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_258 : testOdd (walkStepPred 2 10 1 18190575 36339688) 41 909 = true := gap5_13_2_wo_258_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_259_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 15 991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_259 : testOdd (walkStepPred 2 10 1 18190575 36339688) 15 991 = true := gap5_13_2_wo_259_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_260_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 36 1021 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_260 : testOdd (walkStepPred 2 10 1 18190575 36339688) 36 1021 = true := gap5_13_2_wo_260_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_261_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 54 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_261 : testOdd (walkStepPred 2 10 1 18190575 36339688) 54 1093 = true := gap5_13_2_wo_261_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_262_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 123 1201 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_262 : testOdd (walkStepPred 2 10 1 18190575 36339688) 123 1201 = true := gap5_13_2_wo_262_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_263_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 168 1447 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_263 : testOdd (walkStepPred 2 10 1 18190575 36339688) 168 1447 = true := gap5_13_2_wo_263_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_264_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 559 1783 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_264 : testOdd (walkStepPred 2 10 1 18190575 36339688) 559 1783 = true := gap5_13_2_wo_264_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_265_pl : PLift (testOdd (walkStepPred 2 10 1 18190575 36339688) 306 2901 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_265 : testOdd (walkStepPred 2 10 1 18190575 36339688) 306 2901 = true := gap5_13_2_wo_265_pl.down

theorem gap5_13_2_wc_266 : testOdd (walkStepPred 2 10 1 18190575 36339688) 16 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_231 gap5_13_2_wo_232

theorem gap5_13_2_wc_267 : testOdd (walkStepPred 2 10 1 18190575 36339688) 57 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_266 gap5_13_2_wo_258

theorem gap5_13_2_wc_268 : testOdd (walkStepPred 2 10 1 18190575 36339688) 72 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_267 gap5_13_2_wo_259

theorem gap5_13_2_wc_269 : testOdd (walkStepPred 2 10 1 18190575 36339688) 108 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_268 gap5_13_2_wo_260

theorem gap5_13_2_wc_270 : testOdd (walkStepPred 2 10 1 18190575 36339688) 162 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_269 gap5_13_2_wo_261

theorem gap5_13_2_wc_271 : testOdd (walkStepPred 2 10 1 18190575 36339688) 285 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_270 gap5_13_2_wo_262

theorem gap5_13_2_wc_272 : testOdd (walkStepPred 2 10 1 18190575 36339688) 453 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_271 gap5_13_2_wo_263

theorem gap5_13_2_wc_273 : testOdd (walkStepPred 2 10 1 18190575 36339688) 1012 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_272 gap5_13_2_wo_264

theorem gap5_13_2_wc_274 : testOdd (walkStepPred 2 10 1 18190575 36339688) 1318 877 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_273 gap5_13_2_wo_265

theorem gap5_13_2_wk_230 : walk 2 11 1 (691+2) 18190575 36339688 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_274

theorem gap5_13_2_wh1_229 : (Nat.ble ((10^21-1)/691+1) 18190575 || walk 2 11 1 (691+2) 18190575 36339688) = true := or_right_true gap5_13_2_wk_230

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_275_pl : PLift (powLoop 691 ((10^21-1)/691+1) (walk 2 11 1 (691+2)) 29 18190575 36339688 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_275 : powLoop 691 ((10^21-1)/691+1) (walk 2 11 1 (691+2)) 29 18190575 36339688 52514 = true := gap5_13_2_wh2_275_pl.down

theorem gap5_13_2_wp691_228 : powLoop 691 ((10^21-1)/691+1) (walk 2 11 1 (691+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_229 gap5_13_2_wh2_275

theorem gap5_13_2_wo_227 : testOdd (walkStepPred 2 11 2 26325 52514) 1 691 = true := testOdd_one (or_right_true gap5_13_2_wp691_228)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_276_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 20 693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_276 : testOdd (walkStepPred 2 11 2 26325 52514) 20 693 = true := gap5_13_2_wo_276_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_281_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 2 819 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_281 : testOdd (walkStepPred 2 10 1 19296225 38545276) 2 819 = true := gap5_13_2_wo_281_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_286_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 113871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_286 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 113871 = true := gap5_13_2_wo_286_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_287_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 116271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_287 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 116271 = true := gap5_13_2_wo_287_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_288_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 118671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_288 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 118671 = true := gap5_13_2_wo_288_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_289_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 121071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_289 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 121071 = true := gap5_13_2_wo_289_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_290_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 123471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_290 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 123471 = true := gap5_13_2_wo_290_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_291_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 125871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_291 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 125871 = true := gap5_13_2_wo_291_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_292_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 128271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_292 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 128271 = true := gap5_13_2_wo_292_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_293_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 130671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_293 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 130671 = true := gap5_13_2_wo_293_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_294_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 133071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_294 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 133071 = true := gap5_13_2_wo_294_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_295_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 135471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_295 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 135471 = true := gap5_13_2_wo_295_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_296_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 137871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_296 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 137871 = true := gap5_13_2_wo_296_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_297_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 140271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_297 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 140271 = true := gap5_13_2_wo_297_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_298_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 142671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_298 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 142671 = true := gap5_13_2_wo_298_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_299_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 145071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_299 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 145071 = true := gap5_13_2_wo_299_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_300_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 147471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_300 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 147471 = true := gap5_13_2_wo_300_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_301_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 149871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_301 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 149871 = true := gap5_13_2_wo_301_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_302_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 152271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_302 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 152271 = true := gap5_13_2_wo_302_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_303_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 154671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_303 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 154671 = true := gap5_13_2_wo_303_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_304_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 157071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_304 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 157071 = true := gap5_13_2_wo_304_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_305_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 159471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_305 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 159471 = true := gap5_13_2_wo_305_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_306_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 161871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_306 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 161871 = true := gap5_13_2_wo_306_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_307_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 164271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_307 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 164271 = true := gap5_13_2_wo_307_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_308_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 166671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_308 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 166671 = true := gap5_13_2_wo_308_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_309_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 169071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_309 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 169071 = true := gap5_13_2_wo_309_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_310_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 171471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_310 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 171471 = true := gap5_13_2_wo_310_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_311_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 173871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_311 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 173871 = true := gap5_13_2_wo_311_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_312_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 176271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_312 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 176271 = true := gap5_13_2_wo_312_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_313_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 178671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_313 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 178671 = true := gap5_13_2_wo_313_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_314_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 181071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_314 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 181071 = true := gap5_13_2_wo_314_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_315_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 183471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_315 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 183471 = true := gap5_13_2_wo_315_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_316_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 185871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_316 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 185871 = true := gap5_13_2_wo_316_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_317_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 188271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_317 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 188271 = true := gap5_13_2_wo_317_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_318_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 190671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_318 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 190671 = true := gap5_13_2_wo_318_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_319_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 193071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_319 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 193071 = true := gap5_13_2_wo_319_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_320_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 195471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_320 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 195471 = true := gap5_13_2_wo_320_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_321_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 197871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_321 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 197871 = true := gap5_13_2_wo_321_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_322_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 200271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_322 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 200271 = true := gap5_13_2_wo_322_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_323_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 202671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_323 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 202671 = true := gap5_13_2_wo_323_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_324_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 205071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_324 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 205071 = true := gap5_13_2_wo_324_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_325_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 207471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_325 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 207471 = true := gap5_13_2_wo_325_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_326_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 209871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_326 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 209871 = true := gap5_13_2_wo_326_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_327_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 212271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_327 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 212271 = true := gap5_13_2_wo_327_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_328_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 214671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_328 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 214671 = true := gap5_13_2_wo_328_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_329_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 217071 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_329 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 217071 = true := gap5_13_2_wo_329_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_330_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 219471 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_330 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 219471 = true := gap5_13_2_wo_330_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_331_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 221871 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_331 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 221871 = true := gap5_13_2_wo_331_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_332_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 224271 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_332 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 1200 224271 = true := gap5_13_2_wo_332_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_333_pl : PLift (testOdd (walkStepPred 2 9 0 15880793175 31761307424) 537 226671 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_333 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 537 226671 = true := gap5_13_2_wo_333_pl.down

theorem gap5_13_2_wc_334 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 2400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_286 gap5_13_2_wo_287

theorem gap5_13_2_wc_335 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 3600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_334 gap5_13_2_wo_288

theorem gap5_13_2_wc_336 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 4800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_335 gap5_13_2_wo_289

theorem gap5_13_2_wc_337 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 6000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_336 gap5_13_2_wo_290

theorem gap5_13_2_wc_338 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 7200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_337 gap5_13_2_wo_291

theorem gap5_13_2_wc_339 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 8400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_338 gap5_13_2_wo_292

theorem gap5_13_2_wc_340 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 9600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_339 gap5_13_2_wo_293

theorem gap5_13_2_wc_341 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 10800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_340 gap5_13_2_wo_294

theorem gap5_13_2_wc_342 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 12000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_341 gap5_13_2_wo_295

theorem gap5_13_2_wc_343 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 13200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_342 gap5_13_2_wo_296

theorem gap5_13_2_wc_344 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 14400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_343 gap5_13_2_wo_297

theorem gap5_13_2_wc_345 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 15600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_344 gap5_13_2_wo_298

theorem gap5_13_2_wc_346 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 16800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_345 gap5_13_2_wo_299

theorem gap5_13_2_wc_347 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 18000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_346 gap5_13_2_wo_300

theorem gap5_13_2_wc_348 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 19200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_347 gap5_13_2_wo_301

theorem gap5_13_2_wc_349 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 20400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_348 gap5_13_2_wo_302

theorem gap5_13_2_wc_350 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 21600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_349 gap5_13_2_wo_303

theorem gap5_13_2_wc_351 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 22800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_350 gap5_13_2_wo_304

theorem gap5_13_2_wc_352 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 24000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_351 gap5_13_2_wo_305

theorem gap5_13_2_wc_353 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 25200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_352 gap5_13_2_wo_306

theorem gap5_13_2_wc_354 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 26400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_353 gap5_13_2_wo_307

theorem gap5_13_2_wc_355 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 27600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_354 gap5_13_2_wo_308

theorem gap5_13_2_wc_356 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 28800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_355 gap5_13_2_wo_309

theorem gap5_13_2_wc_357 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 30000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_356 gap5_13_2_wo_310

theorem gap5_13_2_wc_358 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 31200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_357 gap5_13_2_wo_311

theorem gap5_13_2_wc_359 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 32400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_358 gap5_13_2_wo_312

theorem gap5_13_2_wc_360 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 33600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_359 gap5_13_2_wo_313

theorem gap5_13_2_wc_361 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 34800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_360 gap5_13_2_wo_314

theorem gap5_13_2_wc_362 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 36000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_361 gap5_13_2_wo_315

theorem gap5_13_2_wc_363 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 37200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_362 gap5_13_2_wo_316

theorem gap5_13_2_wc_364 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 38400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_363 gap5_13_2_wo_317

theorem gap5_13_2_wc_365 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 39600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_364 gap5_13_2_wo_318

theorem gap5_13_2_wc_366 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 40800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_365 gap5_13_2_wo_319

theorem gap5_13_2_wc_367 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 42000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_366 gap5_13_2_wo_320

theorem gap5_13_2_wc_368 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 43200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_367 gap5_13_2_wo_321

theorem gap5_13_2_wc_369 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 44400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_368 gap5_13_2_wo_322

theorem gap5_13_2_wc_370 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 45600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_369 gap5_13_2_wo_323

theorem gap5_13_2_wc_371 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 46800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_370 gap5_13_2_wo_324

theorem gap5_13_2_wc_372 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 48000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_371 gap5_13_2_wo_325

theorem gap5_13_2_wc_373 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 49200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_372 gap5_13_2_wo_326

theorem gap5_13_2_wc_374 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 50400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_373 gap5_13_2_wo_327

theorem gap5_13_2_wc_375 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 51600 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_374 gap5_13_2_wo_328

theorem gap5_13_2_wc_376 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 52800 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_375 gap5_13_2_wo_329

theorem gap5_13_2_wc_377 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 54000 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_376 gap5_13_2_wo_330

theorem gap5_13_2_wc_378 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 55200 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_377 gap5_13_2_wo_331

theorem gap5_13_2_wc_379 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 56400 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_378 gap5_13_2_wo_332

theorem gap5_13_2_wc_380 : testOdd (walkStepPred 2 9 0 15880793175 31761307424) 56937 113871 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_379 gap5_13_2_wo_333

theorem gap5_13_2_wk_285 : walk 2 10 0 (823+2) 15880793175 31761307424 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_380

theorem gap5_13_2_wh1_284 : (Nat.ble ((10^21-1)/823+1) 15880793175 || walk 2 10 0 (823+2) 15880793175 31761307424) = true := or_right_true gap5_13_2_wk_285

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_381_pl : PLift (powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 29 15880793175 31761307424 38545276 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_381 : powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 29 15880793175 31761307424 38545276 = true := gap5_13_2_wh2_381_pl.down

theorem gap5_13_2_wp823_283 : powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 30 19296225 38545276 38545276 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_284 gap5_13_2_wh2_381

theorem gap5_13_2_wo_282 : testOdd (walkStepPred 2 10 1 19296225 38545276) 1 823 = true := testOdd_one (or_right_true gap5_13_2_wp823_283)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_382_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 14 825 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_382 : testOdd (walkStepPred 2 10 1 19296225 38545276) 14 825 = true := gap5_13_2_wo_382_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_387_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 19431 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_387 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 19431 = true := gap5_13_2_wo_387_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_388_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 21831 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_388 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 21831 = true := gap5_13_2_wo_388_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_389_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 24231 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_389 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 24231 = true := gap5_13_2_wo_389_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_390_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 26631 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_390 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 26631 = true := gap5_13_2_wo_390_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_391_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 29031 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_391 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 29031 = true := gap5_13_2_wo_391_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_392_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 31431 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_392 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 31431 = true := gap5_13_2_wo_392_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_393_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 33831 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_393 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 33831 = true := gap5_13_2_wo_393_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_394_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 36231 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_394 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 1200 36231 = true := gap5_13_2_wo_394_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_395_pl : PLift (testOdd (walkStepPred 2 9 0 16459679925 32917665704) 117 38631 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_395 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 117 38631 = true := gap5_13_2_wo_395_pl.down

theorem gap5_13_2_wc_396 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 2400 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_387 gap5_13_2_wo_388

theorem gap5_13_2_wc_397 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 3600 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_396 gap5_13_2_wo_389

theorem gap5_13_2_wc_398 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 4800 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_397 gap5_13_2_wo_390

theorem gap5_13_2_wc_399 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 6000 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_398 gap5_13_2_wo_391

theorem gap5_13_2_wc_400 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 7200 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_399 gap5_13_2_wo_392

theorem gap5_13_2_wc_401 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 8400 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_400 gap5_13_2_wo_393

theorem gap5_13_2_wc_402 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 9600 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_401 gap5_13_2_wo_394

theorem gap5_13_2_wc_403 : testOdd (walkStepPred 2 9 0 16459679925 32917665704) 9717 19431 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_402 gap5_13_2_wo_395

theorem gap5_13_2_wk_386 : walk 2 10 0 (853+2) 16459679925 32917665704 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_403

theorem gap5_13_2_wh1_385 : (Nat.ble ((10^21-1)/853+1) 16459679925 || walk 2 10 0 (853+2) 16459679925 32917665704) = true := or_right_true gap5_13_2_wk_386

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_404_pl : PLift (powLoop 853 ((10^21-1)/853+1) (walk 2 10 0 (853+2)) 29 16459679925 32917665704 38545276 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_404 : powLoop 853 ((10^21-1)/853+1) (walk 2 10 0 (853+2)) 29 16459679925 32917665704 38545276 = true := gap5_13_2_wh2_404_pl.down

theorem gap5_13_2_wp853_384 : powLoop 853 ((10^21-1)/853+1) (walk 2 10 0 (853+2)) 30 19296225 38545276 38545276 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_385 gap5_13_2_wh2_404

theorem gap5_13_2_wo_383 : testOdd (walkStepPred 2 10 1 19296225 38545276) 1 853 = true := testOdd_one (or_right_true gap5_13_2_wp853_384)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_405_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 98 855 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_405 : testOdd (walkStepPred 2 10 1 19296225 38545276) 98 855 = true := gap5_13_2_wo_405_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_406_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 75 1051 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_406 : testOdd (walkStepPred 2 10 1 19296225 38545276) 75 1051 = true := gap5_13_2_wo_406_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_407_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 111 1201 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_407 : testOdd (walkStepPred 2 10 1 19296225 38545276) 111 1201 = true := gap5_13_2_wo_407_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_408_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 168 1423 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_408 : testOdd (walkStepPred 2 10 1 19296225 38545276) 168 1423 = true := gap5_13_2_wo_408_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_409_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 57 1759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_409 : testOdd (walkStepPred 2 10 1 19296225 38545276) 57 1759 = true := gap5_13_2_wo_409_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_410_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 242 1873 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_410 : testOdd (walkStepPred 2 10 1 19296225 38545276) 242 1873 = true := gap5_13_2_wo_410_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_411_pl : PLift (testOdd (walkStepPred 2 10 1 19296225 38545276) 460 2357 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_411 : testOdd (walkStepPred 2 10 1 19296225 38545276) 460 2357 = true := gap5_13_2_wo_411_pl.down

theorem gap5_13_2_wc_412 : testOdd (walkStepPred 2 10 1 19296225 38545276) 3 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_281 gap5_13_2_wo_282

theorem gap5_13_2_wc_413 : testOdd (walkStepPred 2 10 1 19296225 38545276) 17 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_412 gap5_13_2_wo_382

theorem gap5_13_2_wc_414 : testOdd (walkStepPred 2 10 1 19296225 38545276) 18 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_413 gap5_13_2_wo_383

theorem gap5_13_2_wc_415 : testOdd (walkStepPred 2 10 1 19296225 38545276) 116 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_414 gap5_13_2_wo_405

theorem gap5_13_2_wc_416 : testOdd (walkStepPred 2 10 1 19296225 38545276) 191 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_415 gap5_13_2_wo_406

theorem gap5_13_2_wc_417 : testOdd (walkStepPred 2 10 1 19296225 38545276) 302 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_416 gap5_13_2_wo_407

theorem gap5_13_2_wc_418 : testOdd (walkStepPred 2 10 1 19296225 38545276) 470 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_417 gap5_13_2_wo_408

theorem gap5_13_2_wc_419 : testOdd (walkStepPred 2 10 1 19296225 38545276) 527 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_418 gap5_13_2_wo_409

theorem gap5_13_2_wc_420 : testOdd (walkStepPred 2 10 1 19296225 38545276) 769 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_419 gap5_13_2_wo_410

theorem gap5_13_2_wc_421 : testOdd (walkStepPred 2 10 1 19296225 38545276) 1229 819 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_420 gap5_13_2_wo_411

theorem gap5_13_2_wk_280 : walk 2 11 1 (733+2) 19296225 38545276 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_421

theorem gap5_13_2_wh1_279 : (Nat.ble ((10^21-1)/733+1) 19296225 || walk 2 11 1 (733+2) 19296225 38545276) = true := or_right_true gap5_13_2_wk_280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_422_pl : PLift (powLoop 733 ((10^21-1)/733+1) (walk 2 11 1 (733+2)) 29 19296225 38545276 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_422 : powLoop 733 ((10^21-1)/733+1) (walk 2 11 1 (733+2)) 29 19296225 38545276 52514 = true := gap5_13_2_wh2_422_pl.down

theorem gap5_13_2_wp733_278 : powLoop 733 ((10^21-1)/733+1) (walk 2 11 1 (733+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_279 gap5_13_2_wh2_422

theorem gap5_13_2_wo_277 : testOdd (walkStepPred 2 11 2 26325 52514) 1 733 = true := testOdd_one (or_right_true gap5_13_2_wp733_278)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_423_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 8 735 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_423 : testOdd (walkStepPred 2 11 2 26325 52514) 8 735 = true := gap5_13_2_wo_423_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_428_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 7 797 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_428 : testOdd (walkStepPred 2 10 1 19770075 39490528) 7 797 = true := gap5_13_2_wo_428_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_433_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 42591 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_433 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 42591 = true := gap5_13_2_wo_433_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_434_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 44991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_434 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 44991 = true := gap5_13_2_wo_434_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_435_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 47391 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_435 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 47391 = true := gap5_13_2_wo_435_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_436_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 49791 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_436 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 49791 = true := gap5_13_2_wo_436_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_437_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 52191 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_437 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 52191 = true := gap5_13_2_wo_437_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_438_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 54591 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_438 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 54591 = true := gap5_13_2_wo_438_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_439_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 56991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_439 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 56991 = true := gap5_13_2_wo_439_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_440_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 59391 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_440 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 59391 = true := gap5_13_2_wo_440_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_441_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 61791 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_441 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 61791 = true := gap5_13_2_wo_441_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_442_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 64191 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_442 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 64191 = true := gap5_13_2_wo_442_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_443_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 66591 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_443 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 66591 = true := gap5_13_2_wo_443_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_444_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 68991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_444 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 68991 = true := gap5_13_2_wo_444_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_445_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 71391 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_445 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 71391 = true := gap5_13_2_wo_445_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_446_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 73791 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_446 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 73791 = true := gap5_13_2_wo_446_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_447_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 76191 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_447 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 76191 = true := gap5_13_2_wo_447_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_448_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 78591 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_448 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 78591 = true := gap5_13_2_wo_448_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_449_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 80991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_449 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 1200 80991 = true := gap5_13_2_wo_449_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_450_pl : PLift (testOdd (walkStepPred 2 9 0 16033530825 32066308736) 896 83391 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_450 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 896 83391 = true := gap5_13_2_wo_450_pl.down

theorem gap5_13_2_wc_451 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 2400 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_433 gap5_13_2_wo_434

theorem gap5_13_2_wc_452 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 3600 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_451 gap5_13_2_wo_435

theorem gap5_13_2_wc_453 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 4800 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_452 gap5_13_2_wo_436

theorem gap5_13_2_wc_454 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 6000 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_453 gap5_13_2_wo_437

theorem gap5_13_2_wc_455 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 7200 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_454 gap5_13_2_wo_438

theorem gap5_13_2_wc_456 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 8400 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_455 gap5_13_2_wo_439

theorem gap5_13_2_wc_457 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 9600 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_456 gap5_13_2_wo_440

theorem gap5_13_2_wc_458 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 10800 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_457 gap5_13_2_wo_441

theorem gap5_13_2_wc_459 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 12000 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_458 gap5_13_2_wo_442

theorem gap5_13_2_wc_460 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 13200 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_459 gap5_13_2_wo_443

theorem gap5_13_2_wc_461 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 14400 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_460 gap5_13_2_wo_444

theorem gap5_13_2_wc_462 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 15600 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_461 gap5_13_2_wo_445

theorem gap5_13_2_wc_463 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 16800 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_462 gap5_13_2_wo_446

theorem gap5_13_2_wc_464 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 18000 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_463 gap5_13_2_wo_447

theorem gap5_13_2_wc_465 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 19200 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_464 gap5_13_2_wo_448

theorem gap5_13_2_wc_466 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 20400 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_465 gap5_13_2_wo_449

theorem gap5_13_2_wc_467 : testOdd (walkStepPred 2 9 0 16033530825 32066308736) 21296 42591 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_466 gap5_13_2_wo_450

theorem gap5_13_2_wk_432 : walk 2 10 0 (811+2) 16033530825 32066308736 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_467

theorem gap5_13_2_wh1_431 : (Nat.ble ((10^21-1)/811+1) 16033530825 || walk 2 10 0 (811+2) 16033530825 32066308736) = true := or_right_true gap5_13_2_wk_432

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_468_pl : PLift (powLoop 811 ((10^21-1)/811+1) (walk 2 10 0 (811+2)) 29 16033530825 32066308736 39490528 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_468 : powLoop 811 ((10^21-1)/811+1) (walk 2 10 0 (811+2)) 29 16033530825 32066308736 39490528 = true := gap5_13_2_wh2_468_pl.down

theorem gap5_13_2_wp811_430 : powLoop 811 ((10^21-1)/811+1) (walk 2 10 0 (811+2)) 30 19770075 39490528 39490528 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_431 gap5_13_2_wh2_468

theorem gap5_13_2_wo_429 : testOdd (walkStepPred 2 10 1 19770075 39490528) 1 811 = true := testOdd_one (or_right_true gap5_13_2_wp811_430)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_469_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 5 813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_469 : testOdd (walkStepPred 2 10 1 19770075 39490528) 5 813 = true := gap5_13_2_wo_469_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_474_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 24133 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_474 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 24133 = true := gap5_13_2_wo_474_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_475_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 26533 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_475 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 26533 = true := gap5_13_2_wo_475_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_476_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 28933 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_476 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 28933 = true := gap5_13_2_wo_476_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_477_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 31333 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_477 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 31333 = true := gap5_13_2_wo_477_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_478_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 33733 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_478 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 33733 = true := gap5_13_2_wo_478_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_479_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 36133 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_479 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 36133 = true := gap5_13_2_wo_479_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_480_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 38533 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_480 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 38533 = true := gap5_13_2_wo_480_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_481_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 40933 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_481 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 40933 = true := gap5_13_2_wo_481_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_482_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 43333 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_482 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 43333 = true := gap5_13_2_wo_482_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_483_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 45733 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_483 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 1200 45733 = true := gap5_13_2_wo_483_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_484_pl : PLift (testOdd (walkStepPred 2 9 0 16270771725 32540195072) 68 48133 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_484 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 68 48133 = true := gap5_13_2_wo_484_pl.down

theorem gap5_13_2_wc_485 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 2400 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_474 gap5_13_2_wo_475

theorem gap5_13_2_wc_486 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 3600 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_485 gap5_13_2_wo_476

theorem gap5_13_2_wc_487 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 4800 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_486 gap5_13_2_wo_477

theorem gap5_13_2_wc_488 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 6000 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_487 gap5_13_2_wo_478

theorem gap5_13_2_wc_489 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 7200 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_488 gap5_13_2_wo_479

theorem gap5_13_2_wc_490 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 8400 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_489 gap5_13_2_wo_480

theorem gap5_13_2_wc_491 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 9600 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_490 gap5_13_2_wo_481

theorem gap5_13_2_wc_492 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 10800 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_491 gap5_13_2_wo_482

theorem gap5_13_2_wc_493 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 12000 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_492 gap5_13_2_wo_483

theorem gap5_13_2_wc_494 : testOdd (walkStepPred 2 9 0 16270771725 32540195072) 12068 24133 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_493 gap5_13_2_wo_484

theorem gap5_13_2_wk_473 : walk 2 10 0 (823+2) 16270771725 32540195072 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_494

theorem gap5_13_2_wh1_472 : (Nat.ble ((10^21-1)/823+1) 16270771725 || walk 2 10 0 (823+2) 16270771725 32540195072) = true := or_right_true gap5_13_2_wk_473

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_495_pl : PLift (powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 29 16270771725 32540195072 39490528 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_495 : powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 29 16270771725 32540195072 39490528 = true := gap5_13_2_wh2_495_pl.down

theorem gap5_13_2_wp823_471 : powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 30 19770075 39490528 39490528 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_472 gap5_13_2_wh2_495

theorem gap5_13_2_wo_470 : testOdd (walkStepPred 2 10 1 19770075 39490528) 1 823 = true := testOdd_one (or_right_true gap5_13_2_wp823_471)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_496_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 56 825 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_496 : testOdd (walkStepPred 2 10 1 19770075 39490528) 56 825 = true := gap5_13_2_wo_496_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_497_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 42 937 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_497 : testOdd (walkStepPred 2 10 1 19770075 39490528) 42 937 = true := gap5_13_2_wo_497_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_498_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 51 1021 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_498 : testOdd (walkStepPred 2 10 1 19770075 39490528) 51 1021 = true := gap5_13_2_wo_498_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_499_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 99 1123 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_499 : testOdd (walkStepPred 2 10 1 19770075 39490528) 99 1123 = true := gap5_13_2_wo_499_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_500_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 101 1321 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_500 : testOdd (walkStepPred 2 10 1 19770075 39490528) 101 1321 = true := gap5_13_2_wo_500_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_501_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 169 1523 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_501 : testOdd (walkStepPred 2 10 1 19770075 39490528) 169 1523 = true := gap5_13_2_wo_501_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_502_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 353 1861 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_502 : testOdd (walkStepPred 2 10 1 19770075 39490528) 353 1861 = true := gap5_13_2_wo_502_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_503_pl : PLift (testOdd (walkStepPred 2 10 1 19770075 39490528) 311 2567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_503 : testOdd (walkStepPred 2 10 1 19770075 39490528) 311 2567 = true := gap5_13_2_wo_503_pl.down

theorem gap5_13_2_wc_504 : testOdd (walkStepPred 2 10 1 19770075 39490528) 8 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_428 gap5_13_2_wo_429

theorem gap5_13_2_wc_505 : testOdd (walkStepPred 2 10 1 19770075 39490528) 13 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_504 gap5_13_2_wo_469

theorem gap5_13_2_wc_506 : testOdd (walkStepPred 2 10 1 19770075 39490528) 14 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_505 gap5_13_2_wo_470

theorem gap5_13_2_wc_507 : testOdd (walkStepPred 2 10 1 19770075 39490528) 70 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_506 gap5_13_2_wo_496

theorem gap5_13_2_wc_508 : testOdd (walkStepPred 2 10 1 19770075 39490528) 112 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_507 gap5_13_2_wo_497

theorem gap5_13_2_wc_509 : testOdd (walkStepPred 2 10 1 19770075 39490528) 163 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_508 gap5_13_2_wo_498

theorem gap5_13_2_wc_510 : testOdd (walkStepPred 2 10 1 19770075 39490528) 262 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_509 gap5_13_2_wo_499

theorem gap5_13_2_wc_511 : testOdd (walkStepPred 2 10 1 19770075 39490528) 363 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_510 gap5_13_2_wo_500

theorem gap5_13_2_wc_512 : testOdd (walkStepPred 2 10 1 19770075 39490528) 532 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_511 gap5_13_2_wo_501

theorem gap5_13_2_wc_513 : testOdd (walkStepPred 2 10 1 19770075 39490528) 885 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_512 gap5_13_2_wo_502

theorem gap5_13_2_wc_514 : testOdd (walkStepPred 2 10 1 19770075 39490528) 1196 797 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_513 gap5_13_2_wo_503

theorem gap5_13_2_wk_427 : walk 2 11 1 (751+2) 19770075 39490528 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_514

theorem gap5_13_2_wh1_426 : (Nat.ble ((10^21-1)/751+1) 19770075 || walk 2 11 1 (751+2) 19770075 39490528) = true := or_right_true gap5_13_2_wk_427

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_515_pl : PLift (powLoop 751 ((10^21-1)/751+1) (walk 2 11 1 (751+2)) 29 19770075 39490528 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_515 : powLoop 751 ((10^21-1)/751+1) (walk 2 11 1 (751+2)) 29 19770075 39490528 52514 = true := gap5_13_2_wh2_515_pl.down

theorem gap5_13_2_wp751_425 : powLoop 751 ((10^21-1)/751+1) (walk 2 11 1 (751+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_426 gap5_13_2_wh2_515

theorem gap5_13_2_wo_424 : testOdd (walkStepPred 2 11 2 26325 52514) 1 751 = true := testOdd_one (or_right_true gap5_13_2_wp751_425)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_516_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 753 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_516 : testOdd (walkStepPred 2 11 2 26325 52514) 2 753 = true := gap5_13_2_wo_516_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_521_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 10 791 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_521 : testOdd (walkStepPred 2 10 1 19928025 39805612) 10 791 = true := gap5_13_2_wo_521_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_526_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 29395 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_526 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 29395 = true := gap5_13_2_wo_526_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_527_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 31795 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_527 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 31795 = true := gap5_13_2_wo_527_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_528_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 34195 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_528 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 34195 = true := gap5_13_2_wo_528_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_529_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 36595 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_529 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 36595 = true := gap5_13_2_wo_529_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_530_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 38995 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_530 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 38995 = true := gap5_13_2_wo_530_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_531_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 41395 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_531 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 41395 = true := gap5_13_2_wo_531_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_532_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 43795 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_532 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 43795 = true := gap5_13_2_wo_532_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_533_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 46195 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_533 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 46195 = true := gap5_13_2_wo_533_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_534_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 48595 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_534 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 48595 = true := gap5_13_2_wo_534_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_535_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 50995 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_535 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 50995 = true := gap5_13_2_wo_535_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_536_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 53395 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_536 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 53395 = true := gap5_13_2_wo_536_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_537_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 55795 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_537 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 1200 55795 = true := gap5_13_2_wo_537_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_538_pl : PLift (testOdd (walkStepPred 2 9 0 16161628275 32322156944) 299 58195 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_538 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 299 58195 = true := gap5_13_2_wo_538_pl.down

theorem gap5_13_2_wc_539 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 2400 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_526 gap5_13_2_wo_527

theorem gap5_13_2_wc_540 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 3600 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_539 gap5_13_2_wo_528

theorem gap5_13_2_wc_541 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 4800 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_540 gap5_13_2_wo_529

theorem gap5_13_2_wc_542 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 6000 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_541 gap5_13_2_wo_530

theorem gap5_13_2_wc_543 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 7200 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_542 gap5_13_2_wo_531

theorem gap5_13_2_wc_544 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 8400 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_543 gap5_13_2_wo_532

theorem gap5_13_2_wc_545 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 9600 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_544 gap5_13_2_wo_533

theorem gap5_13_2_wc_546 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 10800 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_545 gap5_13_2_wo_534

theorem gap5_13_2_wc_547 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 12000 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_546 gap5_13_2_wo_535

theorem gap5_13_2_wc_548 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 13200 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_547 gap5_13_2_wo_536

theorem gap5_13_2_wc_549 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 14400 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_548 gap5_13_2_wo_537

theorem gap5_13_2_wc_550 : testOdd (walkStepPred 2 9 0 16161628275 32322156944) 14699 29395 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_549 gap5_13_2_wo_538

theorem gap5_13_2_wk_525 : walk 2 10 0 (811+2) 16161628275 32322156944 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_550

theorem gap5_13_2_wh1_524 : (Nat.ble ((10^21-1)/811+1) 16161628275 || walk 2 10 0 (811+2) 16161628275 32322156944) = true := or_right_true gap5_13_2_wk_525

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_551_pl : PLift (powLoop 811 ((10^21-1)/811+1) (walk 2 10 0 (811+2)) 29 16161628275 32322156944 39805612 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_551 : powLoop 811 ((10^21-1)/811+1) (walk 2 10 0 (811+2)) 29 16161628275 32322156944 39805612 = true := gap5_13_2_wh2_551_pl.down

theorem gap5_13_2_wp811_523 : powLoop 811 ((10^21-1)/811+1) (walk 2 10 0 (811+2)) 30 19928025 39805612 39805612 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_524 gap5_13_2_wh2_551

theorem gap5_13_2_wo_522 : testOdd (walkStepPred 2 10 1 19928025 39805612) 1 811 = true := testOdd_one (or_right_true gap5_13_2_wp811_523)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_552_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 5 813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_552 : testOdd (walkStepPred 2 10 1 19928025 39805612) 5 813 = true := gap5_13_2_wo_552_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_557_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 19239 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_557 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 19239 = true := gap5_13_2_wo_557_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_558_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 21639 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_558 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 21639 = true := gap5_13_2_wo_558_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_559_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 24039 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_559 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 24039 = true := gap5_13_2_wo_559_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_560_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 26439 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_560 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 26439 = true := gap5_13_2_wo_560_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_561_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 28839 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_561 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 28839 = true := gap5_13_2_wo_561_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_562_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 31239 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_562 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 31239 = true := gap5_13_2_wo_562_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_563_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 33639 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_563 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 33639 = true := gap5_13_2_wo_563_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_564_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 36039 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_564 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 1200 36039 = true := gap5_13_2_wo_564_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_565_pl : PLift (testOdd (walkStepPred 2 9 0 16400764575 32799824288) 21 38439 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_565 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 21 38439 = true := gap5_13_2_wo_565_pl.down

theorem gap5_13_2_wc_566 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 2400 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_557 gap5_13_2_wo_558

theorem gap5_13_2_wc_567 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 3600 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_566 gap5_13_2_wo_559

theorem gap5_13_2_wc_568 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 4800 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_567 gap5_13_2_wo_560

theorem gap5_13_2_wc_569 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 6000 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_568 gap5_13_2_wo_561

theorem gap5_13_2_wc_570 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 7200 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_569 gap5_13_2_wo_562

theorem gap5_13_2_wc_571 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 8400 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_570 gap5_13_2_wo_563

theorem gap5_13_2_wc_572 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 9600 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_571 gap5_13_2_wo_564

theorem gap5_13_2_wc_573 : testOdd (walkStepPred 2 9 0 16400764575 32799824288) 9621 19239 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_572 gap5_13_2_wo_565

theorem gap5_13_2_wk_556 : walk 2 10 0 (823+2) 16400764575 32799824288 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_573

theorem gap5_13_2_wh1_555 : (Nat.ble ((10^21-1)/823+1) 16400764575 || walk 2 10 0 (823+2) 16400764575 32799824288) = true := or_right_true gap5_13_2_wk_556

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_574_pl : PLift (powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 29 16400764575 32799824288 39805612 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_574 : powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 29 16400764575 32799824288 39805612 = true := gap5_13_2_wh2_574_pl.down

theorem gap5_13_2_wp823_554 : powLoop 823 ((10^21-1)/823+1) (walk 2 10 0 (823+2)) 30 19928025 39805612 39805612 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_555 gap5_13_2_wh2_574

theorem gap5_13_2_wo_553 : testOdd (walkStepPred 2 10 1 19928025 39805612) 1 823 = true := testOdd_one (or_right_true gap5_13_2_wp823_554)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_575_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 41 825 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_575 : testOdd (walkStepPred 2 10 1 19928025 39805612) 41 825 = true := gap5_13_2_wo_575_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_576_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 78 907 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_576 : testOdd (walkStepPred 2 10 1 19928025 39805612) 78 907 = true := gap5_13_2_wo_576_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_577_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 117 1063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_577 : testOdd (walkStepPred 2 10 1 19928025 39805612) 117 1063 = true := gap5_13_2_wo_577_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_578_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 96 1297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_578 : testOdd (walkStepPred 2 10 1 19928025 39805612) 96 1297 = true := gap5_13_2_wo_578_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_579_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 144 1489 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_579 : testOdd (walkStepPred 2 10 1 19928025 39805612) 144 1489 = true := gap5_13_2_wo_579_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_580_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 258 1777 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_580 : testOdd (walkStepPred 2 10 1 19928025 39805612) 258 1777 = true := gap5_13_2_wo_580_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_581_pl : PLift (testOdd (walkStepPred 2 10 1 19928025 39805612) 436 2293 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_581 : testOdd (walkStepPred 2 10 1 19928025 39805612) 436 2293 = true := gap5_13_2_wo_581_pl.down

theorem gap5_13_2_wc_582 : testOdd (walkStepPred 2 10 1 19928025 39805612) 11 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_521 gap5_13_2_wo_522

theorem gap5_13_2_wc_583 : testOdd (walkStepPred 2 10 1 19928025 39805612) 16 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_582 gap5_13_2_wo_552

theorem gap5_13_2_wc_584 : testOdd (walkStepPred 2 10 1 19928025 39805612) 17 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_583 gap5_13_2_wo_553

theorem gap5_13_2_wc_585 : testOdd (walkStepPred 2 10 1 19928025 39805612) 58 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_584 gap5_13_2_wo_575

theorem gap5_13_2_wc_586 : testOdd (walkStepPred 2 10 1 19928025 39805612) 136 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_585 gap5_13_2_wo_576

theorem gap5_13_2_wc_587 : testOdd (walkStepPred 2 10 1 19928025 39805612) 253 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_586 gap5_13_2_wo_577

theorem gap5_13_2_wc_588 : testOdd (walkStepPred 2 10 1 19928025 39805612) 349 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_587 gap5_13_2_wo_578

theorem gap5_13_2_wc_589 : testOdd (walkStepPred 2 10 1 19928025 39805612) 493 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_588 gap5_13_2_wo_579

theorem gap5_13_2_wc_590 : testOdd (walkStepPred 2 10 1 19928025 39805612) 751 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_589 gap5_13_2_wo_580

theorem gap5_13_2_wc_591 : testOdd (walkStepPred 2 10 1 19928025 39805612) 1187 791 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_590 gap5_13_2_wo_581

theorem gap5_13_2_wk_520 : walk 2 11 1 (757+2) 19928025 39805612 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_591

theorem gap5_13_2_wh1_519 : (Nat.ble ((10^21-1)/757+1) 19928025 || walk 2 11 1 (757+2) 19928025 39805612) = true := or_right_true gap5_13_2_wk_520

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_592_pl : PLift (powLoop 757 ((10^21-1)/757+1) (walk 2 11 1 (757+2)) 29 19928025 39805612 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_592 : powLoop 757 ((10^21-1)/757+1) (walk 2 11 1 (757+2)) 29 19928025 39805612 52514 = true := gap5_13_2_wh2_592_pl.down

theorem gap5_13_2_wp757_518 : powLoop 757 ((10^21-1)/757+1) (walk 2 11 1 (757+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_519 gap5_13_2_wh2_592

theorem gap5_13_2_wo_517 : testOdd (walkStepPred 2 11 2 26325 52514) 1 757 = true := testOdd_one (or_right_true gap5_13_2_wp757_518)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_593_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 14 759 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_593 : testOdd (walkStepPred 2 11 2 26325 52514) 14 759 = true := gap5_13_2_wo_593_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_598_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 17 789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_598 : testOdd (walkStepPred 2 10 1 20717775 41381032) 17 789 = true := gap5_13_2_wo_598_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_599_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 27 823 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_599 : testOdd (walkStepPred 2 10 1 20717775 41381032) 27 823 = true := gap5_13_2_wo_599_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_600_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 72 877 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_600 : testOdd (walkStepPred 2 10 1 20717775 41381032) 72 877 = true := gap5_13_2_wo_600_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_601_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 180 1021 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_601 : testOdd (walkStepPred 2 10 1 20717775 41381032) 180 1021 = true := gap5_13_2_wo_601_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_602_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 51 1381 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_602 : testOdd (walkStepPred 2 10 1 20717775 41381032) 51 1381 = true := gap5_13_2_wo_602_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_603_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 72 1483 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_603 : testOdd (walkStepPred 2 10 1 20717775 41381032) 72 1483 = true := gap5_13_2_wo_603_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_604_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 192 1627 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_604 : testOdd (walkStepPred 2 10 1 20717775 41381032) 192 1627 = true := gap5_13_2_wo_604_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_605_pl : PLift (testOdd (walkStepPred 2 10 1 20717775 41381032) 517 2011 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_605 : testOdd (walkStepPred 2 10 1 20717775 41381032) 517 2011 = true := gap5_13_2_wo_605_pl.down

theorem gap5_13_2_wc_606 : testOdd (walkStepPred 2 10 1 20717775 41381032) 44 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_598 gap5_13_2_wo_599

theorem gap5_13_2_wc_607 : testOdd (walkStepPred 2 10 1 20717775 41381032) 116 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_606 gap5_13_2_wo_600

theorem gap5_13_2_wc_608 : testOdd (walkStepPred 2 10 1 20717775 41381032) 296 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_607 gap5_13_2_wo_601

theorem gap5_13_2_wc_609 : testOdd (walkStepPred 2 10 1 20717775 41381032) 347 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_608 gap5_13_2_wo_602

theorem gap5_13_2_wc_610 : testOdd (walkStepPred 2 10 1 20717775 41381032) 419 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_609 gap5_13_2_wo_603

theorem gap5_13_2_wc_611 : testOdd (walkStepPred 2 10 1 20717775 41381032) 611 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_610 gap5_13_2_wo_604

theorem gap5_13_2_wc_612 : testOdd (walkStepPred 2 10 1 20717775 41381032) 1128 789 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_611 gap5_13_2_wo_605

theorem gap5_13_2_wk_597 : walk 2 11 1 (787+2) 20717775 41381032 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_612

theorem gap5_13_2_wh1_596 : (Nat.ble ((10^21-1)/787+1) 20717775 || walk 2 11 1 (787+2) 20717775 41381032) = true := or_right_true gap5_13_2_wk_597

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_613_pl : PLift (powLoop 787 ((10^21-1)/787+1) (walk 2 11 1 (787+2)) 29 20717775 41381032 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_613 : powLoop 787 ((10^21-1)/787+1) (walk 2 11 1 (787+2)) 29 20717775 41381032 52514 = true := gap5_13_2_wh2_613_pl.down

theorem gap5_13_2_wp787_595 : powLoop 787 ((10^21-1)/787+1) (walk 2 11 1 (787+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_596 gap5_13_2_wh2_613

theorem gap5_13_2_wo_594 : testOdd (walkStepPred 2 11 2 26325 52514) 1 787 = true := testOdd_one (or_right_true gap5_13_2_wp787_595)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_614_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 789 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_614 : testOdd (walkStepPred 2 11 2 26325 52514) 11 789 = true := gap5_13_2_wo_614_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_619_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 89 813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_619 : testOdd (walkStepPred 2 10 1 21349575 42641368) 89 813 = true := gap5_13_2_wo_619_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_620_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 51 991 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_620 : testOdd (walkStepPred 2 10 1 21349575 42641368) 51 991 = true := gap5_13_2_wo_620_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_621_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 99 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_621 : testOdd (walkStepPred 2 10 1 21349575 42641368) 99 1093 = true := gap5_13_2_wo_621_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_622_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 81 1291 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_622 : testOdd (walkStepPred 2 10 1 21349575 42641368) 81 1291 = true := gap5_13_2_wo_622_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_623_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 120 1453 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_623 : testOdd (walkStepPred 2 10 1 21349575 42641368) 120 1453 = true := gap5_13_2_wo_623_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_624_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 60 1693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_624 : testOdd (walkStepPred 2 10 1 21349575 42641368) 60 1693 = true := gap5_13_2_wo_624_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_625_pl : PLift (testOdd (walkStepPred 2 10 1 21349575 42641368) 572 1813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_625 : testOdd (walkStepPred 2 10 1 21349575 42641368) 572 1813 = true := gap5_13_2_wo_625_pl.down

theorem gap5_13_2_wc_626 : testOdd (walkStepPred 2 10 1 21349575 42641368) 140 813 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_619 gap5_13_2_wo_620

theorem gap5_13_2_wc_627 : testOdd (walkStepPred 2 10 1 21349575 42641368) 239 813 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_626 gap5_13_2_wo_621

theorem gap5_13_2_wc_628 : testOdd (walkStepPred 2 10 1 21349575 42641368) 320 813 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_627 gap5_13_2_wo_622

theorem gap5_13_2_wc_629 : testOdd (walkStepPred 2 10 1 21349575 42641368) 440 813 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_628 gap5_13_2_wo_623

theorem gap5_13_2_wc_630 : testOdd (walkStepPred 2 10 1 21349575 42641368) 500 813 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_629 gap5_13_2_wo_624

theorem gap5_13_2_wc_631 : testOdd (walkStepPred 2 10 1 21349575 42641368) 1072 813 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_630 gap5_13_2_wo_625

theorem gap5_13_2_wk_618 : walk 2 11 1 (811+2) 21349575 42641368 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_631

theorem gap5_13_2_wh1_617 : (Nat.ble ((10^21-1)/811+1) 21349575 || walk 2 11 1 (811+2) 21349575 42641368) = true := or_right_true gap5_13_2_wk_618

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_632_pl : PLift (powLoop 811 ((10^21-1)/811+1) (walk 2 11 1 (811+2)) 29 21349575 42641368 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_632 : powLoop 811 ((10^21-1)/811+1) (walk 2 11 1 (811+2)) 29 21349575 42641368 52514 = true := gap5_13_2_wh2_632_pl.down

theorem gap5_13_2_wp811_616 : powLoop 811 ((10^21-1)/811+1) (walk 2 11 1 (811+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_617 gap5_13_2_wh2_632

theorem gap5_13_2_wo_615 : testOdd (walkStepPred 2 11 2 26325 52514) 1 811 = true := testOdd_one (or_right_true gap5_13_2_wp811_616)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_633_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 5 813 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_633 : testOdd (walkStepPred 2 11 2 26325 52514) 5 813 = true := gap5_13_2_wo_633_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_638_pl : PLift (testOdd (walkStepPred 2 10 1 21665475 43271536) 98 825 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_638 : testOdd (walkStepPred 2 10 1 21665475 43271536) 98 825 = true := gap5_13_2_wo_638_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_639_pl : PLift (testOdd (walkStepPred 2 10 1 21665475 43271536) 66 1021 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_639 : testOdd (walkStepPred 2 10 1 21665475 43271536) 66 1021 = true := gap5_13_2_wo_639_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_640_pl : PLift (testOdd (walkStepPred 2 10 1 21665475 43271536) 87 1153 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_640 : testOdd (walkStepPred 2 10 1 21665475 43271536) 87 1153 = true := gap5_13_2_wo_640_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_641_pl : PLift (testOdd (walkStepPred 2 10 1 21665475 43271536) 183 1327 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_641 : testOdd (walkStepPred 2 10 1 21665475 43271536) 183 1327 = true := gap5_13_2_wo_641_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_642_pl : PLift (testOdd (walkStepPred 2 10 1 21665475 43271536) 390 1693 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_642 : testOdd (walkStepPred 2 10 1 21665475 43271536) 390 1693 = true := gap5_13_2_wo_642_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_643_pl : PLift (testOdd (walkStepPred 2 10 1 21665475 43271536) 224 2473 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_643 : testOdd (walkStepPred 2 10 1 21665475 43271536) 224 2473 = true := gap5_13_2_wo_643_pl.down

theorem gap5_13_2_wc_644 : testOdd (walkStepPred 2 10 1 21665475 43271536) 164 825 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_638 gap5_13_2_wo_639

theorem gap5_13_2_wc_645 : testOdd (walkStepPred 2 10 1 21665475 43271536) 251 825 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_644 gap5_13_2_wo_640

theorem gap5_13_2_wc_646 : testOdd (walkStepPred 2 10 1 21665475 43271536) 434 825 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_645 gap5_13_2_wo_641

theorem gap5_13_2_wc_647 : testOdd (walkStepPred 2 10 1 21665475 43271536) 824 825 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_646 gap5_13_2_wo_642

theorem gap5_13_2_wc_648 : testOdd (walkStepPred 2 10 1 21665475 43271536) 1048 825 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_647 gap5_13_2_wo_643

theorem gap5_13_2_wk_637 : walk 2 11 1 (823+2) 21665475 43271536 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_648

theorem gap5_13_2_wh1_636 : (Nat.ble ((10^21-1)/823+1) 21665475 || walk 2 11 1 (823+2) 21665475 43271536) = true := or_right_true gap5_13_2_wk_637

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_649_pl : PLift (powLoop 823 ((10^21-1)/823+1) (walk 2 11 1 (823+2)) 29 21665475 43271536 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_649 : powLoop 823 ((10^21-1)/823+1) (walk 2 11 1 (823+2)) 29 21665475 43271536 52514 = true := gap5_13_2_wh2_649_pl.down

theorem gap5_13_2_wp823_635 : powLoop 823 ((10^21-1)/823+1) (walk 2 11 1 (823+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_636 gap5_13_2_wh2_649

theorem gap5_13_2_wo_634 : testOdd (walkStepPred 2 11 2 26325 52514) 1 823 = true := testOdd_one (or_right_true gap5_13_2_wp823_635)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_650_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 14 825 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_650 : testOdd (walkStepPred 2 11 2 26325 52514) 14 825 = true := gap5_13_2_wo_650_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_655_pl : PLift (testOdd (walkStepPred 2 10 1 22455225 44846956) 134 855 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_655 : testOdd (walkStepPred 2 10 1 22455225 44846956) 134 855 = true := gap5_13_2_wo_655_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_656_pl : PLift (testOdd (walkStepPred 2 10 1 22455225 44846956) 90 1123 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_656 : testOdd (walkStepPred 2 10 1 22455225 44846956) 90 1123 = true := gap5_13_2_wo_656_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_657_pl : PLift (testOdd (walkStepPred 2 10 1 22455225 44846956) 114 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_657 : testOdd (walkStepPred 2 10 1 22455225 44846956) 114 1303 = true := gap5_13_2_wo_657_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_658_pl : PLift (testOdd (walkStepPred 2 10 1 22455225 44846956) 123 1531 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_658 : testOdd (walkStepPred 2 10 1 22455225 44846956) 123 1531 = true := gap5_13_2_wo_658_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_659_pl : PLift (testOdd (walkStepPred 2 10 1 22455225 44846956) 528 1777 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_659 : testOdd (walkStepPred 2 10 1 22455225 44846956) 528 1777 = true := gap5_13_2_wo_659_pl.down

theorem gap5_13_2_wc_660 : testOdd (walkStepPred 2 10 1 22455225 44846956) 224 855 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_655 gap5_13_2_wo_656

theorem gap5_13_2_wc_661 : testOdd (walkStepPred 2 10 1 22455225 44846956) 338 855 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_660 gap5_13_2_wo_657

theorem gap5_13_2_wc_662 : testOdd (walkStepPred 2 10 1 22455225 44846956) 461 855 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_661 gap5_13_2_wo_658

theorem gap5_13_2_wc_663 : testOdd (walkStepPred 2 10 1 22455225 44846956) 989 855 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_662 gap5_13_2_wo_659

theorem gap5_13_2_wk_654 : walk 2 11 1 (853+2) 22455225 44846956 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_663

theorem gap5_13_2_wh1_653 : (Nat.ble ((10^21-1)/853+1) 22455225 || walk 2 11 1 (853+2) 22455225 44846956) = true := or_right_true gap5_13_2_wk_654

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_664_pl : PLift (powLoop 853 ((10^21-1)/853+1) (walk 2 11 1 (853+2)) 29 22455225 44846956 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_664 : powLoop 853 ((10^21-1)/853+1) (walk 2 11 1 (853+2)) 29 22455225 44846956 52514 = true := gap5_13_2_wh2_664_pl.down

theorem gap5_13_2_wp853_652 : powLoop 853 ((10^21-1)/853+1) (walk 2 11 1 (853+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_653 gap5_13_2_wh2_664

theorem gap5_13_2_wo_651 : testOdd (walkStepPred 2 11 2 26325 52514) 1 853 = true := testOdd_one (or_right_true gap5_13_2_wp853_652)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_665_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 855 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_665 : testOdd (walkStepPred 2 11 2 26325 52514) 11 855 = true := gap5_13_2_wo_665_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_670_pl : PLift (testOdd (walkStepPred 2 10 1 23087025 46107292) 107 879 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_670 : testOdd (walkStepPred 2 10 1 23087025 46107292) 107 879 = true := gap5_13_2_wo_670_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_671_pl : PLift (testOdd (walkStepPred 2 10 1 23087025 46107292) 144 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_671 : testOdd (walkStepPred 2 10 1 23087025 46107292) 144 1093 = true := gap5_13_2_wo_671_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_672_pl : PLift (testOdd (walkStepPred 2 10 1 23087025 46107292) 198 1381 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_672 : testOdd (walkStepPred 2 10 1 23087025 46107292) 198 1381 = true := gap5_13_2_wo_672_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_673_pl : PLift (testOdd (walkStepPred 2 10 1 23087025 46107292) 496 1777 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_673 : testOdd (walkStepPred 2 10 1 23087025 46107292) 496 1777 = true := gap5_13_2_wo_673_pl.down

theorem gap5_13_2_wc_674 : testOdd (walkStepPred 2 10 1 23087025 46107292) 251 879 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_670 gap5_13_2_wo_671

theorem gap5_13_2_wc_675 : testOdd (walkStepPred 2 10 1 23087025 46107292) 449 879 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_674 gap5_13_2_wo_672

theorem gap5_13_2_wc_676 : testOdd (walkStepPred 2 10 1 23087025 46107292) 945 879 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_675 gap5_13_2_wo_673

theorem gap5_13_2_wk_669 : walk 2 11 1 (877+2) 23087025 46107292 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_676

theorem gap5_13_2_wh1_668 : (Nat.ble ((10^21-1)/877+1) 23087025 || walk 2 11 1 (877+2) 23087025 46107292) = true := or_right_true gap5_13_2_wk_669

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_677_pl : PLift (powLoop 877 ((10^21-1)/877+1) (walk 2 11 1 (877+2)) 29 23087025 46107292 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_677 : powLoop 877 ((10^21-1)/877+1) (walk 2 11 1 (877+2)) 29 23087025 46107292 52514 = true := gap5_13_2_wh2_677_pl.down

theorem gap5_13_2_wp877_667 : powLoop 877 ((10^21-1)/877+1) (walk 2 11 1 (877+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_668 gap5_13_2_wh2_677

theorem gap5_13_2_wo_666 : testOdd (walkStepPred 2 11 2 26325 52514) 1 877 = true := testOdd_one (or_right_true gap5_13_2_wp877_667)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_678_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 14 879 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_678 : testOdd (walkStepPred 2 11 2 26325 52514) 14 879 = true := gap5_13_2_wo_678_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_683_pl : PLift (testOdd (walkStepPred 2 10 1 23876775 47682712) 77 909 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_683 : testOdd (walkStepPred 2 10 1 23876775 47682712) 77 909 = true := gap5_13_2_wo_683_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_684_pl : PLift (testOdd (walkStepPred 2 10 1 23876775 47682712) 87 1063 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_684 : testOdd (walkStepPred 2 10 1 23876775 47682712) 87 1063 = true := gap5_13_2_wo_684_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_685_pl : PLift (testOdd (walkStepPred 2 10 1 23876775 47682712) 180 1237 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_685 : testOdd (walkStepPred 2 10 1 23876775 47682712) 180 1237 = true := gap5_13_2_wo_685_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_686_pl : PLift (testOdd (walkStepPred 2 10 1 23876775 47682712) 552 1597 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_686 : testOdd (walkStepPred 2 10 1 23876775 47682712) 552 1597 = true := gap5_13_2_wo_686_pl.down

theorem gap5_13_2_wc_687 : testOdd (walkStepPred 2 10 1 23876775 47682712) 164 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_683 gap5_13_2_wo_684

theorem gap5_13_2_wc_688 : testOdd (walkStepPred 2 10 1 23876775 47682712) 344 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_687 gap5_13_2_wo_685

theorem gap5_13_2_wc_689 : testOdd (walkStepPred 2 10 1 23876775 47682712) 896 909 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_688 gap5_13_2_wo_686

theorem gap5_13_2_wk_682 : walk 2 11 1 (907+2) 23876775 47682712 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_689

theorem gap5_13_2_wh1_681 : (Nat.ble ((10^21-1)/907+1) 23876775 || walk 2 11 1 (907+2) 23876775 47682712) = true := or_right_true gap5_13_2_wk_682

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_690_pl : PLift (powLoop 907 ((10^21-1)/907+1) (walk 2 11 1 (907+2)) 29 23876775 47682712 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_690 : powLoop 907 ((10^21-1)/907+1) (walk 2 11 1 (907+2)) 29 23876775 47682712 52514 = true := gap5_13_2_wh2_690_pl.down

theorem gap5_13_2_wp907_680 : powLoop 907 ((10^21-1)/907+1) (walk 2 11 1 (907+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_681 gap5_13_2_wh2_690

theorem gap5_13_2_wo_679 : testOdd (walkStepPred 2 11 2 26325 52514) 1 907 = true := testOdd_one (or_right_true gap5_13_2_wp907_680)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_691_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 14 909 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_691 : testOdd (walkStepPred 2 11 2 26325 52514) 14 909 = true := gap5_13_2_wo_691_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_696_pl : PLift (testOdd (walkStepPred 2 10 1 24666525 49258132) 107 939 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_696 : testOdd (walkStepPred 2 10 1 24666525 49258132) 107 939 = true := gap5_13_2_wo_696_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_697_pl : PLift (testOdd (walkStepPred 2 10 1 24666525 49258132) 87 1153 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_697 : testOdd (walkStepPred 2 10 1 24666525 49258132) 87 1153 = true := gap5_13_2_wo_697_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_698_pl : PLift (testOdd (walkStepPred 2 10 1 24666525 49258132) 120 1327 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_698 : testOdd (walkStepPred 2 10 1 24666525 49258132) 120 1327 = true := gap5_13_2_wo_698_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_699_pl : PLift (testOdd (walkStepPred 2 10 1 24666525 49258132) 535 1567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_699 : testOdd (walkStepPred 2 10 1 24666525 49258132) 535 1567 = true := gap5_13_2_wo_699_pl.down

theorem gap5_13_2_wc_700 : testOdd (walkStepPred 2 10 1 24666525 49258132) 194 939 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_696 gap5_13_2_wo_697

theorem gap5_13_2_wc_701 : testOdd (walkStepPred 2 10 1 24666525 49258132) 314 939 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_700 gap5_13_2_wo_698

theorem gap5_13_2_wc_702 : testOdd (walkStepPred 2 10 1 24666525 49258132) 849 939 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_701 gap5_13_2_wo_699

theorem gap5_13_2_wk_695 : walk 2 11 1 (937+2) 24666525 49258132 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_702

theorem gap5_13_2_wh1_694 : (Nat.ble ((10^21-1)/937+1) 24666525 || walk 2 11 1 (937+2) 24666525 49258132) = true := or_right_true gap5_13_2_wk_695

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_703_pl : PLift (powLoop 937 ((10^21-1)/937+1) (walk 2 11 1 (937+2)) 29 24666525 49258132 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_703 : powLoop 937 ((10^21-1)/937+1) (walk 2 11 1 (937+2)) 29 24666525 49258132 52514 = true := gap5_13_2_wh2_703_pl.down

theorem gap5_13_2_wp937_693 : powLoop 937 ((10^21-1)/937+1) (walk 2 11 1 (937+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_694 gap5_13_2_wh2_703

theorem gap5_13_2_wo_692 : testOdd (walkStepPred 2 11 2 26325 52514) 1 937 = true := testOdd_one (or_right_true gap5_13_2_wp937_693)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_704_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 14 939 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_704 : testOdd (walkStepPred 2 11 2 26325 52514) 14 939 = true := gap5_13_2_wo_704_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_709_pl : PLift (testOdd (walkStepPred 2 10 1 25456275 50833552) 77 969 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_709 : testOdd (walkStepPred 2 10 1 25456275 50833552) 77 969 = true := gap5_13_2_wo_709_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_710_pl : PLift (testOdd (walkStepPred 2 10 1 25456275 50833552) 99 1123 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_710 : testOdd (walkStepPred 2 10 1 25456275 50833552) 99 1123 = true := gap5_13_2_wo_710_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_711_pl : PLift (testOdd (walkStepPred 2 10 1 25456275 50833552) 213 1321 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_711 : testOdd (walkStepPred 2 10 1 25456275 50833552) 213 1321 = true := gap5_13_2_wo_711_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_712_pl : PLift (testOdd (walkStepPred 2 10 1 25456275 50833552) 417 1747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_712 : testOdd (walkStepPred 2 10 1 25456275 50833552) 417 1747 = true := gap5_13_2_wo_712_pl.down

theorem gap5_13_2_wc_713 : testOdd (walkStepPred 2 10 1 25456275 50833552) 176 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_709 gap5_13_2_wo_710

theorem gap5_13_2_wc_714 : testOdd (walkStepPred 2 10 1 25456275 50833552) 389 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_713 gap5_13_2_wo_711

theorem gap5_13_2_wc_715 : testOdd (walkStepPred 2 10 1 25456275 50833552) 806 969 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_714 gap5_13_2_wo_712

theorem gap5_13_2_wk_708 : walk 2 11 1 (967+2) 25456275 50833552 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_715

theorem gap5_13_2_wh1_707 : (Nat.ble ((10^21-1)/967+1) 25456275 || walk 2 11 1 (967+2) 25456275 50833552) = true := or_right_true gap5_13_2_wk_708

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_716_pl : PLift (powLoop 967 ((10^21-1)/967+1) (walk 2 11 1 (967+2)) 29 25456275 50833552 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_716 : powLoop 967 ((10^21-1)/967+1) (walk 2 11 1 (967+2)) 29 25456275 50833552 52514 = true := gap5_13_2_wh2_716_pl.down

theorem gap5_13_2_wp967_706 : powLoop 967 ((10^21-1)/967+1) (walk 2 11 1 (967+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_707 gap5_13_2_wh2_716

theorem gap5_13_2_wo_705 : testOdd (walkStepPred 2 11 2 26325 52514) 1 967 = true := testOdd_one (or_right_true gap5_13_2_wp967_706)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_717_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 969 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_717 : testOdd (walkStepPred 2 11 2 26325 52514) 11 969 = true := gap5_13_2_wo_717_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_722_pl : PLift (testOdd (walkStepPred 2 10 1 26088075 52093888) 227 993 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_722 : testOdd (walkStepPred 2 10 1 26088075 52093888) 227 993 = true := gap5_13_2_wo_722_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_723_pl : PLift (testOdd (walkStepPred 2 10 1 26088075 52093888) 90 1447 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_723 : testOdd (walkStepPred 2 10 1 26088075 52093888) 90 1447 = true := gap5_13_2_wo_723_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_724_pl : PLift (testOdd (walkStepPred 2 10 1 26088075 52093888) 457 1627 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_724 : testOdd (walkStepPred 2 10 1 26088075 52093888) 457 1627 = true := gap5_13_2_wo_724_pl.down

theorem gap5_13_2_wc_725 : testOdd (walkStepPred 2 10 1 26088075 52093888) 317 993 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_722 gap5_13_2_wo_723

theorem gap5_13_2_wc_726 : testOdd (walkStepPred 2 10 1 26088075 52093888) 774 993 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_725 gap5_13_2_wo_724

theorem gap5_13_2_wk_721 : walk 2 11 1 (991+2) 26088075 52093888 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_726

theorem gap5_13_2_wh1_720 : (Nat.ble ((10^21-1)/991+1) 26088075 || walk 2 11 1 (991+2) 26088075 52093888) = true := or_right_true gap5_13_2_wk_721

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_727_pl : PLift (powLoop 991 ((10^21-1)/991+1) (walk 2 11 1 (991+2)) 29 26088075 52093888 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_727 : powLoop 991 ((10^21-1)/991+1) (walk 2 11 1 (991+2)) 29 26088075 52093888 52514 = true := gap5_13_2_wh2_727_pl.down

theorem gap5_13_2_wp991_719 : powLoop 991 ((10^21-1)/991+1) (walk 2 11 1 (991+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_720 gap5_13_2_wh2_727

theorem gap5_13_2_wo_718 : testOdd (walkStepPred 2 11 2 26325 52514) 1 991 = true := testOdd_one (or_right_true gap5_13_2_wp991_719)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_728_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 993 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_728 : testOdd (walkStepPred 2 11 2 26325 52514) 2 993 = true := gap5_13_2_wo_728_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_733_pl : PLift (testOdd (walkStepPred 2 10 1 26246025 52408972) 47 999 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_733 : testOdd (walkStepPred 2 10 1 26246025 52408972) 47 999 = true := gap5_13_2_wo_733_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_734_pl : PLift (testOdd (walkStepPred 2 10 1 26246025 52408972) 105 1093 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_734 : testOdd (walkStepPred 2 10 1 26246025 52408972) 105 1093 = true := gap5_13_2_wo_734_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_735_pl : PLift (testOdd (walkStepPred 2 10 1 26246025 52408972) 315 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_735 : testOdd (walkStepPred 2 10 1 26246025 52408972) 315 1303 = true := gap5_13_2_wo_735_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_736_pl : PLift (testOdd (walkStepPred 2 10 1 26246025 52408972) 298 1933 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_736 : testOdd (walkStepPred 2 10 1 26246025 52408972) 298 1933 = true := gap5_13_2_wo_736_pl.down

theorem gap5_13_2_wc_737 : testOdd (walkStepPred 2 10 1 26246025 52408972) 152 999 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_733 gap5_13_2_wo_734

theorem gap5_13_2_wc_738 : testOdd (walkStepPred 2 10 1 26246025 52408972) 467 999 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_737 gap5_13_2_wo_735

theorem gap5_13_2_wc_739 : testOdd (walkStepPred 2 10 1 26246025 52408972) 765 999 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_738 gap5_13_2_wo_736

theorem gap5_13_2_wk_732 : walk 2 11 1 (997+2) 26246025 52408972 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_739

theorem gap5_13_2_wh1_731 : (Nat.ble ((10^21-1)/997+1) 26246025 || walk 2 11 1 (997+2) 26246025 52408972) = true := or_right_true gap5_13_2_wk_732

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_740_pl : PLift (powLoop 997 ((10^21-1)/997+1) (walk 2 11 1 (997+2)) 29 26246025 52408972 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_740 : powLoop 997 ((10^21-1)/997+1) (walk 2 11 1 (997+2)) 29 26246025 52408972 52514 = true := gap5_13_2_wh2_740_pl.down

theorem gap5_13_2_wp997_730 : powLoop 997 ((10^21-1)/997+1) (walk 2 11 1 (997+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_731 gap5_13_2_wh2_740

theorem gap5_13_2_wo_729 : testOdd (walkStepPred 2 11 2 26325 52514) 1 997 = true := testOdd_one (or_right_true gap5_13_2_wp997_730)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_741_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 999 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_741 : testOdd (walkStepPred 2 11 2 26325 52514) 11 999 = true := gap5_13_2_wo_741_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_746_pl : PLift (testOdd (walkStepPred 2 10 1 26877825 53669308) 200 1023 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_746 : testOdd (walkStepPred 2 10 1 26877825 53669308) 200 1023 = true := gap5_13_2_wo_746_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_747_pl : PLift (testOdd (walkStepPred 2 10 1 26877825 53669308) 189 1423 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_747 : testOdd (walkStepPred 2 10 1 26877825 53669308) 189 1423 = true := gap5_13_2_wo_747_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_748_pl : PLift (testOdd (walkStepPred 2 10 1 26877825 53669308) 346 1801 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_748 : testOdd (walkStepPred 2 10 1 26877825 53669308) 346 1801 = true := gap5_13_2_wo_748_pl.down

theorem gap5_13_2_wc_749 : testOdd (walkStepPred 2 10 1 26877825 53669308) 389 1023 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_746 gap5_13_2_wo_747

theorem gap5_13_2_wc_750 : testOdd (walkStepPred 2 10 1 26877825 53669308) 735 1023 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_749 gap5_13_2_wo_748

theorem gap5_13_2_wk_745 : walk 2 11 1 (1021+2) 26877825 53669308 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_750

theorem gap5_13_2_wh1_744 : (Nat.ble ((10^21-1)/1021+1) 26877825 || walk 2 11 1 (1021+2) 26877825 53669308) = true := or_right_true gap5_13_2_wk_745

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_751_pl : PLift (powLoop 1021 ((10^21-1)/1021+1) (walk 2 11 1 (1021+2)) 29 26877825 53669308 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_751 : powLoop 1021 ((10^21-1)/1021+1) (walk 2 11 1 (1021+2)) 29 26877825 53669308 52514 = true := gap5_13_2_wh2_751_pl.down

theorem gap5_13_2_wp1021_743 : powLoop 1021 ((10^21-1)/1021+1) (walk 2 11 1 (1021+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_744 gap5_13_2_wh2_751

theorem gap5_13_2_wo_742 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1021 = true := testOdd_one (or_right_true gap5_13_2_wp1021_743)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_752_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 5 1023 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_752 : testOdd (walkStepPred 2 11 2 26325 52514) 5 1023 = true := gap5_13_2_wo_752_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_757_pl : PLift (testOdd (walkStepPred 2 10 1 27193725 54299476) 98 1035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_757 : testOdd (walkStepPred 2 10 1 27193725 54299476) 98 1035 = true := gap5_13_2_wo_757_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_758_pl : PLift (testOdd (walkStepPred 2 10 1 27193725 54299476) 48 1231 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_758 : testOdd (walkStepPred 2 10 1 27193725 54299476) 48 1231 = true := gap5_13_2_wo_758_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_759_pl : PLift (testOdd (walkStepPred 2 10 1 27193725 54299476) 236 1327 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_759 : testOdd (walkStepPred 2 10 1 27193725 54299476) 236 1327 = true := gap5_13_2_wo_759_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_760_pl : PLift (testOdd (walkStepPred 2 10 1 27193725 54299476) 339 1799 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_760 : testOdd (walkStepPred 2 10 1 27193725 54299476) 339 1799 = true := gap5_13_2_wo_760_pl.down

theorem gap5_13_2_wc_761 : testOdd (walkStepPred 2 10 1 27193725 54299476) 146 1035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_757 gap5_13_2_wo_758

theorem gap5_13_2_wc_762 : testOdd (walkStepPred 2 10 1 27193725 54299476) 382 1035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_761 gap5_13_2_wo_759

theorem gap5_13_2_wc_763 : testOdd (walkStepPred 2 10 1 27193725 54299476) 721 1035 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_762 gap5_13_2_wo_760

theorem gap5_13_2_wk_756 : walk 2 11 1 (1033+2) 27193725 54299476 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_763

theorem gap5_13_2_wh1_755 : (Nat.ble ((10^21-1)/1033+1) 27193725 || walk 2 11 1 (1033+2) 27193725 54299476) = true := or_right_true gap5_13_2_wk_756

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_764_pl : PLift (powLoop 1033 ((10^21-1)/1033+1) (walk 2 11 1 (1033+2)) 29 27193725 54299476 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_764 : powLoop 1033 ((10^21-1)/1033+1) (walk 2 11 1 (1033+2)) 29 27193725 54299476 52514 = true := gap5_13_2_wh2_764_pl.down

theorem gap5_13_2_wp1033_754 : powLoop 1033 ((10^21-1)/1033+1) (walk 2 11 1 (1033+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_755 gap5_13_2_wh2_764

theorem gap5_13_2_wo_753 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1033 = true := testOdd_one (or_right_true gap5_13_2_wp1033_754)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_765_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 8 1035 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_765 : testOdd (walkStepPred 2 11 2 26325 52514) 8 1035 = true := gap5_13_2_wo_765_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_770_pl : PLift (testOdd (walkStepPred 2 10 1 27667575 55244728) 125 1053 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_770 : testOdd (walkStepPred 2 10 1 27667575 55244728) 125 1053 = true := gap5_13_2_wo_770_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_771_pl : PLift (testOdd (walkStepPred 2 10 1 27667575 55244728) 347 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_771 : testOdd (walkStepPred 2 10 1 27667575 55244728) 347 1303 = true := gap5_13_2_wo_771_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_772_pl : PLift (testOdd (walkStepPred 2 10 1 27667575 55244728) 226 1997 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_772 : testOdd (walkStepPred 2 10 1 27667575 55244728) 226 1997 = true := gap5_13_2_wo_772_pl.down

theorem gap5_13_2_wc_773 : testOdd (walkStepPred 2 10 1 27667575 55244728) 472 1053 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_770 gap5_13_2_wo_771

theorem gap5_13_2_wc_774 : testOdd (walkStepPred 2 10 1 27667575 55244728) 698 1053 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_773 gap5_13_2_wo_772

theorem gap5_13_2_wk_769 : walk 2 11 1 (1051+2) 27667575 55244728 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_774

theorem gap5_13_2_wh1_768 : (Nat.ble ((10^21-1)/1051+1) 27667575 || walk 2 11 1 (1051+2) 27667575 55244728) = true := or_right_true gap5_13_2_wk_769

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_775_pl : PLift (powLoop 1051 ((10^21-1)/1051+1) (walk 2 11 1 (1051+2)) 29 27667575 55244728 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_775 : powLoop 1051 ((10^21-1)/1051+1) (walk 2 11 1 (1051+2)) 29 27667575 55244728 52514 = true := gap5_13_2_wh2_775_pl.down

theorem gap5_13_2_wp1051_767 : powLoop 1051 ((10^21-1)/1051+1) (walk 2 11 1 (1051+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_768 gap5_13_2_wh2_775

theorem gap5_13_2_wo_766 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1051 = true := testOdd_one (or_right_true gap5_13_2_wp1051_767)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_776_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 5 1053 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_776 : testOdd (walkStepPred 2 11 2 26325 52514) 5 1053 = true := gap5_13_2_wo_776_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_781_pl : PLift (testOdd (walkStepPred 2 10 1 27983475 55874896) 116 1065 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_781 : testOdd (walkStepPred 2 10 1 27983475 55874896) 116 1065 = true := gap5_13_2_wo_781_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_782_pl : PLift (testOdd (walkStepPred 2 10 1 27983475 55874896) 225 1297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_782 : testOdd (walkStepPred 2 10 1 27983475 55874896) 225 1297 = true := gap5_13_2_wo_782_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_783_pl : PLift (testOdd (walkStepPred 2 10 1 27983475 55874896) 343 1747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_783 : testOdd (walkStepPred 2 10 1 27983475 55874896) 343 1747 = true := gap5_13_2_wo_783_pl.down

theorem gap5_13_2_wc_784 : testOdd (walkStepPred 2 10 1 27983475 55874896) 341 1065 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_781 gap5_13_2_wo_782

theorem gap5_13_2_wc_785 : testOdd (walkStepPred 2 10 1 27983475 55874896) 684 1065 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_784 gap5_13_2_wo_783

theorem gap5_13_2_wk_780 : walk 2 11 1 (1063+2) 27983475 55874896 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_785

theorem gap5_13_2_wh1_779 : (Nat.ble ((10^21-1)/1063+1) 27983475 || walk 2 11 1 (1063+2) 27983475 55874896) = true := or_right_true gap5_13_2_wk_780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_786_pl : PLift (powLoop 1063 ((10^21-1)/1063+1) (walk 2 11 1 (1063+2)) 29 27983475 55874896 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_786 : powLoop 1063 ((10^21-1)/1063+1) (walk 2 11 1 (1063+2)) 29 27983475 55874896 52514 = true := gap5_13_2_wh2_786_pl.down

theorem gap5_13_2_wp1063_778 : powLoop 1063 ((10^21-1)/1063+1) (walk 2 11 1 (1063+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_779 gap5_13_2_wh2_786

theorem gap5_13_2_wo_777 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1063 = true := testOdd_one (or_right_true gap5_13_2_wp1063_778)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_787_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 11 1065 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_787 : testOdd (walkStepPred 2 11 2 26325 52514) 11 1065 = true := gap5_13_2_wo_787_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_792_pl : PLift (testOdd (walkStepPred 2 10 1 28615275 57135232) 104 1089 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_792 : testOdd (walkStepPred 2 10 1 28615275 57135232) 104 1089 = true := gap5_13_2_wo_792_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_793_pl : PLift (testOdd (walkStepPred 2 10 1 28615275 57135232) 225 1297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_793 : testOdd (walkStepPred 2 10 1 28615275 57135232) 225 1297 = true := gap5_13_2_wo_793_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_794_pl : PLift (testOdd (walkStepPred 2 10 1 28615275 57135232) 329 1747 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_794 : testOdd (walkStepPred 2 10 1 28615275 57135232) 329 1747 = true := gap5_13_2_wo_794_pl.down

theorem gap5_13_2_wc_795 : testOdd (walkStepPred 2 10 1 28615275 57135232) 329 1089 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_792 gap5_13_2_wo_793

theorem gap5_13_2_wc_796 : testOdd (walkStepPred 2 10 1 28615275 57135232) 658 1089 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_795 gap5_13_2_wo_794

theorem gap5_13_2_wk_791 : walk 2 11 1 (1087+2) 28615275 57135232 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_796

theorem gap5_13_2_wh1_790 : (Nat.ble ((10^21-1)/1087+1) 28615275 || walk 2 11 1 (1087+2) 28615275 57135232) = true := or_right_true gap5_13_2_wk_791

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_797_pl : PLift (powLoop 1087 ((10^21-1)/1087+1) (walk 2 11 1 (1087+2)) 29 28615275 57135232 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_797 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 11 1 (1087+2)) 29 28615275 57135232 52514 = true := gap5_13_2_wh2_797_pl.down

theorem gap5_13_2_wp1087_789 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 11 1 (1087+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_790 gap5_13_2_wh2_797

theorem gap5_13_2_wo_788 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1087 = true := testOdd_one (or_right_true gap5_13_2_wp1087_789)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_798_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 2 1089 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_798 : testOdd (walkStepPred 2 11 2 26325 52514) 2 1089 = true := gap5_13_2_wo_798_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_803_pl : PLift (testOdd (walkStepPred 2 10 1 28773225 57450316) 236 1095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_803 : testOdd (walkStepPred 2 10 1 28773225 57450316) 236 1095 = true := gap5_13_2_wo_803_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_804_pl : PLift (testOdd (walkStepPred 2 10 1 28773225 57450316) 415 1567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_804 : testOdd (walkStepPred 2 10 1 28773225 57450316) 415 1567 = true := gap5_13_2_wo_804_pl.down

theorem gap5_13_2_wc_805 : testOdd (walkStepPred 2 10 1 28773225 57450316) 651 1095 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_803 gap5_13_2_wo_804

theorem gap5_13_2_wk_802 : walk 2 11 1 (1093+2) 28773225 57450316 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_805

theorem gap5_13_2_wh1_801 : (Nat.ble ((10^21-1)/1093+1) 28773225 || walk 2 11 1 (1093+2) 28773225 57450316) = true := or_right_true gap5_13_2_wk_802

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_806_pl : PLift (powLoop 1093 ((10^21-1)/1093+1) (walk 2 11 1 (1093+2)) 29 28773225 57450316 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_806 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 11 1 (1093+2)) 29 28773225 57450316 52514 = true := gap5_13_2_wh2_806_pl.down

theorem gap5_13_2_wp1093_800 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 11 1 (1093+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_801 gap5_13_2_wh2_806

theorem gap5_13_2_wo_799 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1093 = true := testOdd_one (or_right_true gap5_13_2_wp1093_800)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_807_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 29 1095 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_807 : testOdd (walkStepPred 2 11 2 26325 52514) 29 1095 = true := gap5_13_2_wo_807_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_812_pl : PLift (testOdd (walkStepPred 2 10 1 30352725 60601156) 206 1155 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_812 : testOdd (walkStepPred 2 10 1 30352725 60601156) 206 1155 = true := gap5_13_2_wo_812_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_813_pl : PLift (testOdd (walkStepPred 2 10 1 30352725 60601156) 383 1567 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_813 : testOdd (walkStepPred 2 10 1 30352725 60601156) 383 1567 = true := gap5_13_2_wo_813_pl.down

theorem gap5_13_2_wc_814 : testOdd (walkStepPred 2 10 1 30352725 60601156) 589 1155 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_812 gap5_13_2_wo_813

theorem gap5_13_2_wk_811 : walk 2 11 1 (1153+2) 30352725 60601156 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_814

theorem gap5_13_2_wh1_810 : (Nat.ble ((10^21-1)/1153+1) 30352725 || walk 2 11 1 (1153+2) 30352725 60601156) = true := or_right_true gap5_13_2_wk_811

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_815_pl : PLift (powLoop 1153 ((10^21-1)/1153+1) (walk 2 11 1 (1153+2)) 29 30352725 60601156 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_815 : powLoop 1153 ((10^21-1)/1153+1) (walk 2 11 1 (1153+2)) 29 30352725 60601156 52514 = true := gap5_13_2_wh2_815_pl.down

theorem gap5_13_2_wp1153_809 : powLoop 1153 ((10^21-1)/1153+1) (walk 2 11 1 (1153+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_810 gap5_13_2_wh2_815

theorem gap5_13_2_wo_808 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1153 = true := testOdd_one (or_right_true gap5_13_2_wp1153_809)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_816_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 19 1155 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_816 : testOdd (walkStepPred 2 11 2 26325 52514) 19 1155 = true := gap5_13_2_wo_816_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_817_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 10 1193 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_817 : testOdd (walkStepPred 2 11 2 26325 52514) 10 1193 = true := gap5_13_2_wo_817_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_822_pl : PLift (testOdd (walkStepPred 2 10 1 31932225 63751996) 269 1215 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_822 : testOdd (walkStepPred 2 10 1 31932225 63751996) 269 1215 = true := gap5_13_2_wo_822_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_823_pl : PLift (testOdd (walkStepPred 2 10 1 31932225 63751996) 260 1753 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_823 : testOdd (walkStepPred 2 10 1 31932225 63751996) 260 1753 = true := gap5_13_2_wo_823_pl.down

theorem gap5_13_2_wc_824 : testOdd (walkStepPred 2 10 1 31932225 63751996) 529 1215 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_822 gap5_13_2_wo_823

theorem gap5_13_2_wk_821 : walk 2 11 1 (1213+2) 31932225 63751996 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_824

theorem gap5_13_2_wh1_820 : (Nat.ble ((10^21-1)/1213+1) 31932225 || walk 2 11 1 (1213+2) 31932225 63751996) = true := or_right_true gap5_13_2_wk_821

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wh2_825_pl : PLift (powLoop 1213 ((10^21-1)/1213+1) (walk 2 11 1 (1213+2)) 29 31932225 63751996 52514 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wh2_825 : powLoop 1213 ((10^21-1)/1213+1) (walk 2 11 1 (1213+2)) 29 31932225 63751996 52514 = true := gap5_13_2_wh2_825_pl.down

theorem gap5_13_2_wp1213_819 : powLoop 1213 ((10^21-1)/1213+1) (walk 2 11 1 (1213+2)) 30 26325 52514 52514 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_wh1_820 gap5_13_2_wh2_825

theorem gap5_13_2_wo_818 : testOdd (walkStepPred 2 11 2 26325 52514) 1 1213 = true := testOdd_one (or_right_true gap5_13_2_wp1213_819)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_826_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 38 1215 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_826 : testOdd (walkStepPred 2 11 2 26325 52514) 38 1215 = true := gap5_13_2_wo_826_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_827_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 3 1291 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_827 : testOdd (walkStepPred 2 11 2 26325 52514) 3 1291 = true := gap5_13_2_wo_827_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_828_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 3 1297 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_828 : testOdd (walkStepPred 2 11 2 26325 52514) 3 1297 = true := gap5_13_2_wo_828_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_829_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 9 1303 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_829 : testOdd (walkStepPred 2 11 2 26325 52514) 9 1303 = true := gap5_13_2_wo_829_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_830_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 30 1321 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_830 : testOdd (walkStepPred 2 11 2 26325 52514) 30 1321 = true := gap5_13_2_wo_830_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_831_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 33 1381 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_831 : testOdd (walkStepPred 2 11 2 26325 52514) 33 1381 = true := gap5_13_2_wo_831_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_832_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 18 1447 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_832 : testOdd (walkStepPred 2 11 2 26325 52514) 18 1447 = true := gap5_13_2_wo_832_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_833_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 57 1483 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_833 : testOdd (walkStepPred 2 11 2 26325 52514) 57 1483 = true := gap5_13_2_wo_833_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_wo_834_pl : PLift (testOdd (walkStepPred 2 11 2 26325 52514) 172 1597 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_wo_834 : testOdd (walkStepPred 2 11 2 26325 52514) 172 1597 = true := gap5_13_2_wo_834_pl.down

theorem gap5_13_2_wc_835 : testOdd (walkStepPred 2 11 2 26325 52514) 6 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wo_6 gap5_13_2_wo_172

theorem gap5_13_2_wc_836 : testOdd (walkStepPred 2 11 2 26325 52514) 7 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_835 gap5_13_2_wo_173

theorem gap5_13_2_wc_837 : testOdd (walkStepPred 2 11 2 26325 52514) 15 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_836 gap5_13_2_wo_226

theorem gap5_13_2_wc_838 : testOdd (walkStepPred 2 11 2 26325 52514) 16 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_837 gap5_13_2_wo_227

theorem gap5_13_2_wc_839 : testOdd (walkStepPred 2 11 2 26325 52514) 36 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_838 gap5_13_2_wo_276

theorem gap5_13_2_wc_840 : testOdd (walkStepPred 2 11 2 26325 52514) 37 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_839 gap5_13_2_wo_277

theorem gap5_13_2_wc_841 : testOdd (walkStepPred 2 11 2 26325 52514) 45 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_840 gap5_13_2_wo_423

theorem gap5_13_2_wc_842 : testOdd (walkStepPred 2 11 2 26325 52514) 46 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_841 gap5_13_2_wo_424

theorem gap5_13_2_wc_843 : testOdd (walkStepPred 2 11 2 26325 52514) 48 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_842 gap5_13_2_wo_516

theorem gap5_13_2_wc_844 : testOdd (walkStepPred 2 11 2 26325 52514) 49 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_843 gap5_13_2_wo_517

theorem gap5_13_2_wc_845 : testOdd (walkStepPred 2 11 2 26325 52514) 63 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_844 gap5_13_2_wo_593

theorem gap5_13_2_wc_846 : testOdd (walkStepPred 2 11 2 26325 52514) 64 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_845 gap5_13_2_wo_594

theorem gap5_13_2_wc_847 : testOdd (walkStepPred 2 11 2 26325 52514) 75 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_846 gap5_13_2_wo_614

theorem gap5_13_2_wc_848 : testOdd (walkStepPred 2 11 2 26325 52514) 76 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_847 gap5_13_2_wo_615

theorem gap5_13_2_wc_849 : testOdd (walkStepPred 2 11 2 26325 52514) 81 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_848 gap5_13_2_wo_633

theorem gap5_13_2_wc_850 : testOdd (walkStepPred 2 11 2 26325 52514) 82 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_849 gap5_13_2_wo_634

theorem gap5_13_2_wc_851 : testOdd (walkStepPred 2 11 2 26325 52514) 96 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_850 gap5_13_2_wo_650

theorem gap5_13_2_wc_852 : testOdd (walkStepPred 2 11 2 26325 52514) 97 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_851 gap5_13_2_wo_651

theorem gap5_13_2_wc_853 : testOdd (walkStepPred 2 11 2 26325 52514) 108 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_852 gap5_13_2_wo_665

theorem gap5_13_2_wc_854 : testOdd (walkStepPred 2 11 2 26325 52514) 109 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_853 gap5_13_2_wo_666

theorem gap5_13_2_wc_855 : testOdd (walkStepPred 2 11 2 26325 52514) 123 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_854 gap5_13_2_wo_678

theorem gap5_13_2_wc_856 : testOdd (walkStepPred 2 11 2 26325 52514) 124 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_855 gap5_13_2_wo_679

theorem gap5_13_2_wc_857 : testOdd (walkStepPred 2 11 2 26325 52514) 138 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_856 gap5_13_2_wo_691

theorem gap5_13_2_wc_858 : testOdd (walkStepPred 2 11 2 26325 52514) 139 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_857 gap5_13_2_wo_692

theorem gap5_13_2_wc_859 : testOdd (walkStepPred 2 11 2 26325 52514) 153 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_858 gap5_13_2_wo_704

theorem gap5_13_2_wc_860 : testOdd (walkStepPred 2 11 2 26325 52514) 154 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_859 gap5_13_2_wo_705

theorem gap5_13_2_wc_861 : testOdd (walkStepPred 2 11 2 26325 52514) 165 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_860 gap5_13_2_wo_717

theorem gap5_13_2_wc_862 : testOdd (walkStepPred 2 11 2 26325 52514) 166 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_861 gap5_13_2_wo_718

theorem gap5_13_2_wc_863 : testOdd (walkStepPred 2 11 2 26325 52514) 168 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_862 gap5_13_2_wo_728

theorem gap5_13_2_wc_864 : testOdd (walkStepPred 2 11 2 26325 52514) 169 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_863 gap5_13_2_wo_729

theorem gap5_13_2_wc_865 : testOdd (walkStepPred 2 11 2 26325 52514) 180 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_864 gap5_13_2_wo_741

theorem gap5_13_2_wc_866 : testOdd (walkStepPred 2 11 2 26325 52514) 181 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_865 gap5_13_2_wo_742

theorem gap5_13_2_wc_867 : testOdd (walkStepPred 2 11 2 26325 52514) 186 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_866 gap5_13_2_wo_752

theorem gap5_13_2_wc_868 : testOdd (walkStepPred 2 11 2 26325 52514) 187 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_867 gap5_13_2_wo_753

theorem gap5_13_2_wc_869 : testOdd (walkStepPred 2 11 2 26325 52514) 195 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_868 gap5_13_2_wo_765

theorem gap5_13_2_wc_870 : testOdd (walkStepPred 2 11 2 26325 52514) 196 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_869 gap5_13_2_wo_766

theorem gap5_13_2_wc_871 : testOdd (walkStepPred 2 11 2 26325 52514) 201 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_870 gap5_13_2_wo_776

theorem gap5_13_2_wc_872 : testOdd (walkStepPred 2 11 2 26325 52514) 202 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_871 gap5_13_2_wo_777

theorem gap5_13_2_wc_873 : testOdd (walkStepPred 2 11 2 26325 52514) 213 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_872 gap5_13_2_wo_787

theorem gap5_13_2_wc_874 : testOdd (walkStepPred 2 11 2 26325 52514) 214 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_873 gap5_13_2_wo_788

theorem gap5_13_2_wc_875 : testOdd (walkStepPred 2 11 2 26325 52514) 216 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_874 gap5_13_2_wo_798

theorem gap5_13_2_wc_876 : testOdd (walkStepPred 2 11 2 26325 52514) 217 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_875 gap5_13_2_wo_799

theorem gap5_13_2_wc_877 : testOdd (walkStepPred 2 11 2 26325 52514) 246 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_876 gap5_13_2_wo_807

theorem gap5_13_2_wc_878 : testOdd (walkStepPred 2 11 2 26325 52514) 247 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_877 gap5_13_2_wo_808

theorem gap5_13_2_wc_879 : testOdd (walkStepPred 2 11 2 26325 52514) 266 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_878 gap5_13_2_wo_816

theorem gap5_13_2_wc_880 : testOdd (walkStepPred 2 11 2 26325 52514) 276 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_879 gap5_13_2_wo_817

theorem gap5_13_2_wc_881 : testOdd (walkStepPred 2 11 2 26325 52514) 277 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_880 gap5_13_2_wo_818

theorem gap5_13_2_wc_882 : testOdd (walkStepPred 2 11 2 26325 52514) 315 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_881 gap5_13_2_wo_826

theorem gap5_13_2_wc_883 : testOdd (walkStepPred 2 11 2 26325 52514) 318 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_882 gap5_13_2_wo_827

theorem gap5_13_2_wc_884 : testOdd (walkStepPred 2 11 2 26325 52514) 321 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_883 gap5_13_2_wo_828

theorem gap5_13_2_wc_885 : testOdd (walkStepPred 2 11 2 26325 52514) 330 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_884 gap5_13_2_wo_829

theorem gap5_13_2_wc_886 : testOdd (walkStepPred 2 11 2 26325 52514) 360 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_885 gap5_13_2_wo_830

theorem gap5_13_2_wc_887 : testOdd (walkStepPred 2 11 2 26325 52514) 393 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_886 gap5_13_2_wo_831

theorem gap5_13_2_wc_888 : testOdd (walkStepPred 2 11 2 26325 52514) 411 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_887 gap5_13_2_wo_832

theorem gap5_13_2_wc_889 : testOdd (walkStepPred 2 11 2 26325 52514) 468 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_888 gap5_13_2_wo_833

theorem gap5_13_2_wc_890 : testOdd (walkStepPred 2 11 2 26325 52514) 640 661 = true := testOdd_split_eq (by decide) (by decide) gap5_13_2_wc_889 gap5_13_2_wo_834

theorem gap5_13_2_w12_5 : walk 2 12 2 660 26325 52514 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5_13_2_wc_890

theorem gap5_13_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 26325 || (gapBody case5_13 2) 26325 52514) = true := or_right_true (or_right_true gap5_13_2_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_GL1h2_891_pl : PLift (powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 29 26325 52514 3751 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_GL1h2_891 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 29 26325 52514 3751 = true := gap5_13_2_GL1h2_891_pl.down

theorem gap5_13_2_GL1_3 : powLoop case5_13.q ((10^21-1)/(case5_13.q^2)+1) (gapBody case5_13 2) 30 2025 3751 3751 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_GL1h1_4 gap5_13_2_GL1h2_891

theorem gap5_13_2_GL0h1_2 : (Nat.ble ((10^21-1)/(case5_13.q^2)+1) 2025 || (gapQ case5_13 2) 2025 3751) = true := or_right_true gap5_13_2_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_13_2_GL0h2_892_pl : PLift (powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 28 2025 3751 121 = true) := ⟨by decide +kernel⟩
theorem gap5_13_2_GL0h2_892 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 28 2025 3751 121 = true := gap5_13_2_GL0h2_892_pl.down

theorem gap5_13_2_gtop_1 : powLoop case5_13.p ((10^21-1)/(case5_13.q^2)+1) (gapQ case5_13 2) 29 405 726 121 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap5_13_2_GL0h1_2 gap5_13_2_GL0h2_892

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro b q exp3 h5b hn7b hn11b h13b h25b hbg hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 h5b hn7b hn11b h13b h25b hbg bound odd abundant primitive card)
