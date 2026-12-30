import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
  lower : 11 ≤ C.p ∧ 13 ≤ C.q ∧ 17 ≤ C.v
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q,C.v], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.v+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q,C.v], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (11 ≤ C.p ∧ 13 ≤ C.q ∧ 17 ≤ C.v) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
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
    · calc 36 * 3 ≤ 27 * 11 * 13 * 17 := by decide
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.p ≤ 27 * C.p * 13 * 17 := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.q ≤ 27 * 11 * C.q * 17 := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.v ≤ 27 * 11 * 13 * C.v := by omega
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

def case11_13_17 : Case := ⟨11,13,17,[2, 5, 6, 7, 8, 19, 35]⟩
def case11_13_19 : Case := ⟨11,13,19,[2, 5, 6, 7, 8, 18]⟩
def case11_13_23 : Case := ⟨11,13,23,[2, 5, 6, 7, 8, 18, 19, 29]⟩
def case11_13_29 : Case := ⟨11,13,29,[2, 5, 6, 7, 8, 18, 19, 35]⟩
def case11_13_31 : Case := ⟨11,13,31,[2, 5, 6, 7, 8, 18, 19, 29]⟩
def case11_13_37 : Case := ⟨11,13,37,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35]⟩
def case11_13_41 : Case := ⟨11,13,41,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35]⟩
def case11_13_43 : Case := ⟨11,13,43,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35]⟩
def case11_13_47 : Case := ⟨11,13,47,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35]⟩
def case11_13_53 : Case := ⟨11,13,53,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35]⟩
def casesList := [case11_13_17, case11_13_19, case11_13_23, case11_13_29, case11_13_31, case11_13_37, case11_13_41, case11_13_43, case11_13_47, case11_13_53]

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
private def candidates3_pl : PLift (∀ v ∈ List.range 59, 17 ≤ v → v.Prime →
    possibleTriple 11 13 v (v+2) →
    ∃ C ∈ casesList, 11 = C.p ∧ 13 = C.q ∧ v = C.v) := ⟨by decide +kernel⟩

theorem candidates3 : ∀ v ∈ List.range 59, 17 ≤ v → v.Prime →
    possibleTriple 11 13 v (v+2) →
    ∃ C ∈ casesList, 11 = C.p ∧ 13 = C.q ∧ v = C.v := candidates3_pl.down

theorem chooseCase3 {p q v : ℕ} (hp_eq : p = 11) (hq_eq : q = 13) (qv : q+2 ≤ v) (vp : v.Prime)
    (poss : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ v → d ≤ v+2 → possibleTriple a b c d) :
    ∃ C ∈ casesList, p = C.p ∧ q = C.q ∧ v = C.v := by
  subst hp_eq; subst hq_eq
  have vl : 17 ≤ v := by
    have : v ≠ 15 := fun h => by subst h; exact absurd vp (by decide)
    have : v ≠ 16 := fun h => by subst h; exact absurd vp (by decide)
    omega
  have vu : v < 59 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 11 13 59 61)
      (poss 11 13 59 61 (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl bad (by omega))
  exact candidates3 v (List.mem_range.mpr vu) vl vp
    (poss 11 13 v _ (by decide) (by decide) (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl)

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
    have h : 65637 ≤ m := by
      dsimp only [m]
      calc 65637 = 27 * 11 * 13 * 17 := by decide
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
    have p1 : 40*11 ≤ 40*powerSum C.p i := Nat.mul_le_mul_left 40 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p2 : 40*11*13 ≤ 40*powerSum C.p i*powerSum C.q j := Nat.mul_le_mul p1 ((ql.trans (Nat.le_self_pow jp.ne' _)).trans (pow_le_sum _ _))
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
    (fit : TailFits 5 ((p,i)::(q,j)::(v,k)::(t,e)::xs)) (hp_eq : p = 11) (hq_eq : q = 13) (rep : LastSingle ((t,e)::xs)) :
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
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (hn5b : ¬ 5 ∣ b) (hn7b : ¬ 7 ∣ b) (h11b : 11 ∣ b) (h13b : 13 ∣ b)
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
  have hp_eq : p = 11 := by
    have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
    have hq11 : 11 < q := largest 11 (Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩)
    have h5n : ¬ 5 ∣ n := by
      intro h; rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h1 | h2
      · exact hn5b h1
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h2; linarith
    have h7n : ¬ 7 ∣ n := by
      intro h; rcases (show Nat.Prime 7 by decide).dvd_mul.mp h with h1 | h2
      · exact hn7b h1
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h2; linarith
    have h11mem : (11, n.factorization 11) ∈ (p, i) :: (v, l) :: (w, m') :: (t, e) :: ys := by
      have h : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h11n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h11mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hpmem : (p, i) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      have hlt : p < 11 := (List.pairwise_cons.mp sorted).1 _ h
      have hppr : p.Prime := tail.2.2.1
      have hodd : Odd p := tail.2.2.2.1
      obtain ⟨k, hk⟩ := hodd
      have : p ≠ 5 := fun h => h5n (h ▸ hpdvd)
      have : p ≠ 7 := fun h => h7n (h ▸ hpdvd)
      have : p ≠ 9 := fun h => by subst h; exact absurd hppr (by decide)
      clear h11b; omega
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
  have hv_eq : v = 13 := by
    have hvn : 13 ∣ n := dvd_mul_of_dvd_left h13b _
    have hvmem : (13, n.factorization 13) ∈ (v, l) :: (w, m') :: (t, e) :: ys := by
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

      clear h11b h13b; omega
  exact select_case3 certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_17_pl : PLift (Seeded case11_13_17) := ⟨
  start (g:=35) (k:=78) (n:=20148) (last:=33)
    (L:=[1, 3, 9, 11, 13, 17, 27, 33]) (D:=[39, 51, 99, 117, 143, 153, 187, 221, 297, 351, 429, 459, 561, 663, 1287, 1683, 1989, 2431, 3861, 5049]) (by decide +kernel)⟩
theorem seed11_13_17 : Seeded case11_13_17 := seed11_13_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 65637 120960) 2 19 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_8 : testOdd (bootStepPred 13365 48 7 65637 120960) 2 19 = true := boot11_13_17_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 65637 120960) 4 23 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_9 : testOdd (bootStepPred 13365 48 7 65637 120960) 4 23 = true := boot11_13_17_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_10_pl : PLift (testOdd (bootStepPred 13365 48 7 65637 120960) 11 31 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_10 : testOdd (bootStepPred 13365 48 7 65637 120960) 11 31 = true := boot11_13_17_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_11_pl : PLift (testOdd (bootStepPred 13365 48 7 65637 120960) 26 53 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_11 : testOdd (bootStepPred 13365 48 7 65637 120960) 26 53 = true := boot11_13_17_bo_11_pl.down

theorem boot11_13_17_bc_12 : testOdd (bootStepPred 13365 48 7 65637 120960) 6 19 = true := testOdd_split_eq (by decide) (by decide) boot11_13_17_bo_8 boot11_13_17_bo_9

theorem boot11_13_17_bc_13 : testOdd (bootStepPred 13365 48 7 65637 120960) 17 19 = true := testOdd_split_eq (by decide) (by decide) boot11_13_17_bc_12 boot11_13_17_bo_10

theorem boot11_13_17_bc_14 : testOdd (bootStepPred 13365 48 7 65637 120960) 43 19 = true := testOdd_split_eq (by decide) (by decide) boot11_13_17_bc_13 boot11_13_17_bo_11

theorem boot11_13_17_b8_7 : bootstrap 13365 48 8 (case11_13_17.v+2) 65637 120960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot11_13_17_bc_14

theorem boot11_13_17_BL2h1_6 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 65637 || (bootBody3 case11_13_17) 65637 120960) = true := or_right_true boot11_13_17_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL2h1_16_pl : PLift ((Nat.ble ((10^21-1)/case11_13_17.v+1) 1115829 || (bootBody3 case11_13_17) 1115829 2063040) = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL2h1_16 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 1115829 || (bootBody3 case11_13_17) 1115829 2063040) = true := boot11_13_17_BL2h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL2h2_17_pl : PLift (powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 28 1115829 2063040 6720 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL2h2_17 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 28 1115829 2063040 6720 = true := boot11_13_17_BL2h2_17_pl.down

theorem boot11_13_17_BL2h2_15 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 29 65637 120960 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL2h1_16 boot11_13_17_BL2h2_17

theorem boot11_13_17_BL2_5 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL2h1_6 boot11_13_17_BL2h2_15

theorem boot11_13_17_BL1h1_4 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 3861 || (bootV3 case11_13_17) 3861 6720) = true := or_right_true boot11_13_17_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_23_pl : PLift (testOdd (bootStepPred 13365 48 7 853281 1581120) 11 19 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_23 : testOdd (bootStepPred 13365 48 7 853281 1581120) 11 19 = true := boot11_13_17_bo_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_24_pl : PLift (testOdd (bootStepPred 13365 48 7 853281 1581120) 29 41 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_24 : testOdd (bootStepPred 13365 48 7 853281 1581120) 29 41 = true := boot11_13_17_bo_24_pl.down

theorem boot11_13_17_bc_25 : testOdd (bootStepPred 13365 48 7 853281 1581120) 40 19 = true := testOdd_split_eq (by decide) (by decide) boot11_13_17_bo_23 boot11_13_17_bo_24

theorem boot11_13_17_b8_22 : bootstrap 13365 48 8 (case11_13_17.v+2) 853281 1581120 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot11_13_17_bc_25

theorem boot11_13_17_BL2h1_21 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 853281 || (bootBody3 case11_13_17) 853281 1581120) = true := or_right_true boot11_13_17_b8_22

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL2h2_26_pl : PLift (powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 29 853281 1581120 87840 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL2h2_26 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 29 853281 1581120 87840 = true := boot11_13_17_BL2h2_26_pl.down

theorem boot11_13_17_BL2_20 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 30 50193 87840 87840 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL2h1_21 boot11_13_17_BL2h2_26

theorem boot11_13_17_BL1h1_19 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 50193 || (bootV3 case11_13_17) 50193 87840) = true := or_right_true boot11_13_17_BL2_20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL1h2_27_pl : PLift (powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 28 50193 87840 480 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL1h2_27 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 28 50193 87840 480 = true := boot11_13_17_BL1h2_27_pl.down

theorem boot11_13_17_BL1h2_18 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 29 3861 6720 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL1h1_19 boot11_13_17_BL1h2_27

theorem boot11_13_17_BL1_3 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL1h1_4 boot11_13_17_BL1h2_18

theorem boot11_13_17_BL0h1_2 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 297 || (bootQ3 case11_13_17) 297 480) = true := or_right_true boot11_13_17_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_35_pl : PLift (testOdd (bootStepPred 13365 48 7 722007 1340640) 9 19 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_35 : testOdd (bootStepPred 13365 48 7 722007 1340640) 9 19 = true := boot11_13_17_bo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_bo_36_pl : PLift (testOdd (bootStepPred 13365 48 7 722007 1340640) 31 37 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_bo_36 : testOdd (bootStepPred 13365 48 7 722007 1340640) 31 37 = true := boot11_13_17_bo_36_pl.down

theorem boot11_13_17_bc_37 : testOdd (bootStepPred 13365 48 7 722007 1340640) 40 19 = true := testOdd_split_eq (by decide) (by decide) boot11_13_17_bo_35 boot11_13_17_bo_36

theorem boot11_13_17_b8_34 : bootstrap 13365 48 8 (case11_13_17.v+2) 722007 1340640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot11_13_17_bc_37

theorem boot11_13_17_BL2h1_33 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 722007 || (bootBody3 case11_13_17) 722007 1340640) = true := or_right_true boot11_13_17_b8_34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL2h2_38_pl : PLift (powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 29 722007 1340640 74480 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL2h2_38 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 29 722007 1340640 74480 = true := boot11_13_17_BL2h2_38_pl.down

theorem boot11_13_17_BL2_32 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (bootBody3 case11_13_17) 30 42471 74480 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL2h1_33 boot11_13_17_BL2h2_38

theorem boot11_13_17_BL1h1_31 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 42471 || (bootV3 case11_13_17) 42471 74480) = true := or_right_true boot11_13_17_BL2_32

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL1h2_39_pl : PLift (powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 29 42471 74480 5320 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL1h2_39 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 29 42471 74480 5320 = true := boot11_13_17_BL1h2_39_pl.down

theorem boot11_13_17_BL1_30 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (bootV3 case11_13_17) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL1h1_31 boot11_13_17_BL1h2_39

theorem boot11_13_17_BL0h1_29 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 3267 || (bootQ3 case11_13_17) 3267 5320) = true := or_right_true boot11_13_17_BL1_30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_17_BL0h2_40_pl : PLift (powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (bootQ3 case11_13_17) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem boot11_13_17_BL0h2_40 : powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (bootQ3 case11_13_17) 28 3267 5320 40 = true := boot11_13_17_BL0h2_40_pl.down

theorem boot11_13_17_BL0h2_28 : powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (bootQ3 case11_13_17) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL0h1_29 boot11_13_17_BL0h2_40

theorem boot11_13_17_btop_1 : powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (bootQ3 case11_13_17) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_17_BL0h1_2 boot11_13_17_BL0h2_28

theorem boot11_13_17 : scanBoot case11_13_17 = true := boot11_13_17_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_2_pl : PLift (scanGap case11_13_17 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_2 : scanGap case11_13_17 2 = true := gap11_13_17_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_5_pl : PLift (scanGap case11_13_17 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_5 : scanGap case11_13_17 5 = true := gap11_13_17_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case11_13_17.v+1) 65637 || (gapBody3 case11_13_17 6) 65637 120960) = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL2h1_6 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 65637 || (gapBody3 case11_13_17 6) 65637 120960) = true := gap11_13_17_6_GL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_wo_10_pl : PLift (testOdd (walkStepPred 6 11 1 1115829 2063040) 2 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_wo_10 : testOdd (walkStepPred 6 11 1 1115829 2063040) 2 19 = true := gap11_13_17_6_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_wo_11_pl : PLift (testOdd (walkStepPred 6 11 1 1115829 2063040) 24 23 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_wo_11 : testOdd (walkStepPred 6 11 1 1115829 2063040) 24 23 = true := gap11_13_17_6_wo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_wo_12_pl : PLift (testOdd (walkStepPred 6 11 1 1115829 2063040) 14 71 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_wo_12 : testOdd (walkStepPred 6 11 1 1115829 2063040) 14 71 = true := gap11_13_17_6_wo_12_pl.down

theorem gap11_13_17_6_wc_13 : testOdd (walkStepPred 6 11 1 1115829 2063040) 26 19 = true := testOdd_split_eq (by decide) (by decide) gap11_13_17_6_wo_10 gap11_13_17_6_wo_11

theorem gap11_13_17_6_wc_14 : testOdd (walkStepPred 6 11 1 1115829 2063040) 40 19 = true := testOdd_split_eq (by decide) (by decide) gap11_13_17_6_wc_13 gap11_13_17_6_wo_12

theorem gap11_13_17_6_w12_9 : walk 6 12 1 (case11_13_17.v+2) 1115829 2063040 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_17_6_wc_14

theorem gap11_13_17_6_GL2h1_8 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 1115829 || (gapBody3 case11_13_17 6) 1115829 2063040) = true := or_right_true (or_right_true gap11_13_17_6_w12_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL2h2_15_pl : PLift (powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 28 1115829 2063040 6720 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL2h2_15 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 28 1115829 2063040 6720 = true := gap11_13_17_6_GL2h2_15_pl.down

theorem gap11_13_17_6_GL2h2_7 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 29 65637 120960 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL2h1_8 gap11_13_17_6_GL2h2_15

theorem gap11_13_17_6_GL2_5 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL2h1_6 gap11_13_17_6_GL2h2_7

theorem gap11_13_17_6_GL1h1_4 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 3861 || (gapV3 case11_13_17 6) 3861 6720) = true := or_right_true gap11_13_17_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL1h2_16_pl : PLift (powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (gapV3 case11_13_17 6) 29 3861 6720 480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL1h2_16 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (gapV3 case11_13_17 6) 29 3861 6720 480 = true := gap11_13_17_6_GL1h2_16_pl.down

theorem gap11_13_17_6_GL1_3 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (gapV3 case11_13_17 6) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL1h1_4 gap11_13_17_6_GL1h2_16

theorem gap11_13_17_6_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 297 || (gapQ3 case11_13_17 6) 297 480) = true := or_right_true gap11_13_17_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL2h1_22_pl : PLift ((Nat.ble ((10^21-1)/case11_13_17.v+1) 722007 || (gapBody3 case11_13_17 6) 722007 1340640) = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL2h1_22 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 722007 || (gapBody3 case11_13_17 6) 722007 1340640) = true := gap11_13_17_6_GL2h1_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_wo_26_pl : PLift (testOdd (walkStepPred 6 11 1 12274119 22865360) 6 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_wo_26 : testOdd (walkStepPred 6 11 1 12274119 22865360) 6 19 = true := gap11_13_17_6_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_wo_27_pl : PLift (testOdd (walkStepPred 6 11 1 12274119 22865360) 8 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_wo_27 : testOdd (walkStepPred 6 11 1 12274119 22865360) 8 31 = true := gap11_13_17_6_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_wo_28_pl : PLift (testOdd (walkStepPred 6 11 1 12274119 22865360) 29 47 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_wo_28 : testOdd (walkStepPred 6 11 1 12274119 22865360) 29 47 = true := gap11_13_17_6_wo_28_pl.down

theorem gap11_13_17_6_wc_29 : testOdd (walkStepPred 6 11 1 12274119 22865360) 14 19 = true := testOdd_split_eq (by decide) (by decide) gap11_13_17_6_wo_26 gap11_13_17_6_wo_27

theorem gap11_13_17_6_wc_30 : testOdd (walkStepPred 6 11 1 12274119 22865360) 43 19 = true := testOdd_split_eq (by decide) (by decide) gap11_13_17_6_wc_29 gap11_13_17_6_wo_28

theorem gap11_13_17_6_w12_25 : walk 6 12 1 (case11_13_17.v+2) 12274119 22865360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_17_6_wc_30

theorem gap11_13_17_6_GL2h1_24 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 12274119 || (gapBody3 case11_13_17 6) 12274119 22865360) = true := or_right_true (or_right_true gap11_13_17_6_w12_25)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL2h2_31_pl : PLift (powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 28 12274119 22865360 74480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL2h2_31 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 28 12274119 22865360 74480 = true := gap11_13_17_6_GL2h2_31_pl.down

theorem gap11_13_17_6_GL2h2_23 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 29 722007 1340640 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL2h1_24 gap11_13_17_6_GL2h2_31

theorem gap11_13_17_6_GL2_21 : powLoop case11_13_17.v ((10^21-1)/case11_13_17.v+1) (gapBody3 case11_13_17 6) 30 42471 74480 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL2h1_22 gap11_13_17_6_GL2h2_23

theorem gap11_13_17_6_GL1h1_20 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 42471 || (gapV3 case11_13_17 6) 42471 74480) = true := or_right_true gap11_13_17_6_GL2_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL1h2_32_pl : PLift (powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (gapV3 case11_13_17 6) 29 42471 74480 5320 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL1h2_32 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (gapV3 case11_13_17 6) 29 42471 74480 5320 = true := gap11_13_17_6_GL1h2_32_pl.down

theorem gap11_13_17_6_GL1_19 : powLoop case11_13_17.q ((10^21-1)/case11_13_17.v+1) (gapV3 case11_13_17 6) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL1h1_20 gap11_13_17_6_GL1h2_32

theorem gap11_13_17_6_GL0h1_18 : (Nat.ble ((10^21-1)/case11_13_17.v+1) 3267 || (gapQ3 case11_13_17 6) 3267 5320) = true := or_right_true gap11_13_17_6_GL1_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_6_GL0h2_33_pl : PLift (powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (gapQ3 case11_13_17 6) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_6_GL0h2_33 : powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (gapQ3 case11_13_17 6) 28 3267 5320 40 = true := gap11_13_17_6_GL0h2_33_pl.down

theorem gap11_13_17_6_GL0h2_17 : powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (gapQ3 case11_13_17 6) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL0h1_18 gap11_13_17_6_GL0h2_33

theorem gap11_13_17_6_gtop_1 : powLoop case11_13_17.p ((10^21-1)/case11_13_17.v+1) (gapQ3 case11_13_17 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_17_6_GL0h1_2 gap11_13_17_6_GL0h2_17

theorem gap11_13_17_6 : scanGap case11_13_17 6 = true := gap11_13_17_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_7_pl : PLift (scanGap case11_13_17 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_7 : scanGap case11_13_17 7 = true := gap11_13_17_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_8_pl : PLift (scanGap case11_13_17 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_8 : scanGap case11_13_17 8 = true := gap11_13_17_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_19_pl : PLift (scanGap case11_13_17 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_19 : scanGap case11_13_17 19 = true := gap11_13_17_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_17_35_pl : PLift (scanGap case11_13_17 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_17_35 : scanGap case11_13_17 35 = true := gap11_13_17_35_pl.down

theorem scan11_13_17 : ScanOK case11_13_17 := ⟨boot11_13_17, fun z hz => by
  simp only [case11_13_17, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_17_2
  · exact gap11_13_17_5
  · exact gap11_13_17_6
  · exact gap11_13_17_7
  · exact gap11_13_17_8
  · exact gap11_13_17_19
  · exact gap11_13_17_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_19_pl : PLift (Seeded case11_13_19) := ⟨
  start (g:=18) (k:=64) (n:=21749) (last:=27)
    (L:=[1, 3, 9, 11, 13, 19, 27]) (D:=[33, 39, 57, 99, 117, 143, 171, 209, 247, 297, 351, 429, 513, 627, 741, 1287, 1881, 2223, 2717, 3861, 5643]) (by decide +kernel)⟩
theorem seed11_13_19 : Seeded case11_13_19 := seed11_13_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 73359 134400) 5 21 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_bo_8 : testOdd (bootStepPred 13365 48 7 73359 134400) 5 21 = true := boot11_13_19_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 73359 134400) 20 31 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_bo_9 : testOdd (bootStepPred 13365 48 7 73359 134400) 20 31 = true := boot11_13_19_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_bo_10_pl : PLift (testOdd (bootStepPred 13365 48 7 73359 134400) 13 71 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_bo_10 : testOdd (bootStepPred 13365 48 7 73359 134400) 13 71 = true := boot11_13_19_bo_10_pl.down

theorem boot11_13_19_bc_11 : testOdd (bootStepPred 13365 48 7 73359 134400) 25 21 = true := testOdd_split_eq (by decide) (by decide) boot11_13_19_bo_8 boot11_13_19_bo_9

theorem boot11_13_19_bc_12 : testOdd (bootStepPred 13365 48 7 73359 134400) 38 21 = true := testOdd_split_eq (by decide) (by decide) boot11_13_19_bc_11 boot11_13_19_bo_10

theorem boot11_13_19_b8_7 : bootstrap 13365 48 8 (case11_13_19.v+2) 73359 134400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot11_13_19_bc_12

theorem boot11_13_19_BL2h1_6 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 73359 || (bootBody3 case11_13_19) 73359 134400) = true := or_right_true boot11_13_19_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_BL2h2_13_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (bootBody3 case11_13_19) 29 73359 134400 6720 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_BL2h2_13 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (bootBody3 case11_13_19) 29 73359 134400 6720 = true := boot11_13_19_BL2h2_13_pl.down

theorem boot11_13_19_BL2_5 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (bootBody3 case11_13_19) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL2h1_6 boot11_13_19_BL2h2_13

theorem boot11_13_19_BL1h1_4 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 3861 || (bootV3 case11_13_19) 3861 6720) = true := or_right_true boot11_13_19_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_BL1h1_15_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 50193 || (bootV3 case11_13_19) 50193 87840) = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_BL1h1_15 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 50193 || (bootV3 case11_13_19) 50193 87840) = true := boot11_13_19_BL1h1_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_BL1h2_16_pl : PLift (powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 28 50193 87840 480 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_BL1h2_16 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 28 50193 87840 480 = true := boot11_13_19_BL1h2_16_pl.down

theorem boot11_13_19_BL1h2_14 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 29 3861 6720 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL1h1_15 boot11_13_19_BL1h2_16

theorem boot11_13_19_BL1_3 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL1h1_4 boot11_13_19_BL1h2_14

theorem boot11_13_19_BL0h1_2 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 297 || (bootQ3 case11_13_19) 297 480) = true := or_right_true boot11_13_19_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_bo_24_pl : PLift (testOdd (bootStepPred 13365 48 7 806949 1489600) 14 21 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_bo_24 : testOdd (bootStepPred 13365 48 7 806949 1489600) 14 21 = true := boot11_13_19_bo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_bo_25_pl : PLift (testOdd (bootStepPred 13365 48 7 806949 1489600) 21 49 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_bo_25 : testOdd (bootStepPred 13365 48 7 806949 1489600) 21 49 = true := boot11_13_19_bo_25_pl.down

theorem boot11_13_19_bc_26 : testOdd (bootStepPred 13365 48 7 806949 1489600) 35 21 = true := testOdd_split_eq (by decide) (by decide) boot11_13_19_bo_24 boot11_13_19_bo_25

theorem boot11_13_19_b8_23 : bootstrap 13365 48 8 (case11_13_19.v+2) 806949 1489600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot11_13_19_bc_26

theorem boot11_13_19_BL2h1_22 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 806949 || (bootBody3 case11_13_19) 806949 1489600) = true := or_right_true boot11_13_19_b8_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_BL2h2_27_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (bootBody3 case11_13_19) 29 806949 1489600 74480 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_BL2h2_27 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (bootBody3 case11_13_19) 29 806949 1489600 74480 = true := boot11_13_19_BL2h2_27_pl.down

theorem boot11_13_19_BL2_21 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (bootBody3 case11_13_19) 30 42471 74480 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL2h1_22 boot11_13_19_BL2h2_27

theorem boot11_13_19_BL1h1_20 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 42471 || (bootV3 case11_13_19) 42471 74480) = true := or_right_true boot11_13_19_BL2_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_BL1h2_28_pl : PLift (powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 29 42471 74480 5320 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_BL1h2_28 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 29 42471 74480 5320 = true := boot11_13_19_BL1h2_28_pl.down

theorem boot11_13_19_BL1_19 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (bootV3 case11_13_19) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL1h1_20 boot11_13_19_BL1h2_28

theorem boot11_13_19_BL0h1_18 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 3267 || (bootQ3 case11_13_19) 3267 5320) = true := or_right_true boot11_13_19_BL1_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_19_BL0h2_29_pl : PLift (powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (bootQ3 case11_13_19) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem boot11_13_19_BL0h2_29 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (bootQ3 case11_13_19) 28 3267 5320 40 = true := boot11_13_19_BL0h2_29_pl.down

theorem boot11_13_19_BL0h2_17 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (bootQ3 case11_13_19) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL0h1_18 boot11_13_19_BL0h2_29

theorem boot11_13_19_btop_1 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (bootQ3 case11_13_19) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_19_BL0h1_2 boot11_13_19_BL0h2_17

theorem boot11_13_19 : scanBoot case11_13_19 = true := boot11_13_19_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_2_pl : PLift (scanGap case11_13_19 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_2 : scanGap case11_13_19 2 = true := gap11_13_19_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_5_pl : PLift (scanGap case11_13_19 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_5 : scanGap case11_13_19 5 = true := gap11_13_19_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_wo_8_pl : PLift (testOdd (walkStepPred 6 11 1 73359 134400) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_wo_8 : testOdd (walkStepPred 6 11 1 73359 134400) 5 21 = true := gap11_13_19_6_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_wo_9_pl : PLift (testOdd (walkStepPred 6 11 1 73359 134400) 15 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_wo_9 : testOdd (walkStepPred 6 11 1 73359 134400) 15 31 = true := gap11_13_19_6_wo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_wo_10_pl : PLift (testOdd (walkStepPred 6 11 1 73359 134400) 18 61 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_wo_10 : testOdd (walkStepPred 6 11 1 73359 134400) 18 61 = true := gap11_13_19_6_wo_10_pl.down

theorem gap11_13_19_6_wc_11 : testOdd (walkStepPred 6 11 1 73359 134400) 20 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_6_wo_8 gap11_13_19_6_wo_9

theorem gap11_13_19_6_wc_12 : testOdd (walkStepPred 6 11 1 73359 134400) 38 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_6_wc_11 gap11_13_19_6_wo_10

theorem gap11_13_19_6_w12_7 : walk 6 12 1 (case11_13_19.v+2) 73359 134400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_6_wc_12

theorem gap11_13_19_6_GL2h1_6 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 73359 || (gapBody3 case11_13_19 6) 73359 134400) = true := or_right_true (or_right_true gap11_13_19_6_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_GL2h2_13_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 6) 29 73359 134400 6720 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_GL2h2_13 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 6) 29 73359 134400 6720 = true := gap11_13_19_6_GL2h2_13_pl.down

theorem gap11_13_19_6_GL2_5 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 6) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_6_GL2h1_6 gap11_13_19_6_GL2h2_13

theorem gap11_13_19_6_GL1h1_4 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 3861 || (gapV3 case11_13_19 6) 3861 6720) = true := or_right_true gap11_13_19_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_GL1h2_14_pl : PLift (powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 6) 29 3861 6720 480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_GL1h2_14 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 6) 29 3861 6720 480 = true := gap11_13_19_6_GL1h2_14_pl.down

theorem gap11_13_19_6_GL1_3 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 6) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_6_GL1h1_4 gap11_13_19_6_GL1h2_14

theorem gap11_13_19_6_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 297 || (gapQ3 case11_13_19 6) 297 480) = true := or_right_true gap11_13_19_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_GL0h1_16_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 3267 || (gapQ3 case11_13_19 6) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_GL0h1_16 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 3267 || (gapQ3 case11_13_19 6) 3267 5320) = true := gap11_13_19_6_GL0h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_GL0h1_18_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 35937 || (gapQ3 case11_13_19 6) 35937 58560) = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_GL0h1_18 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 35937 || (gapQ3 case11_13_19 6) 35937 58560) = true := gap11_13_19_6_GL0h1_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_6_GL0h2_19_pl : PLift (powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 6) 27 35937 58560 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_6_GL0h2_19 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 6) 27 35937 58560 40 = true := gap11_13_19_6_GL0h2_19_pl.down

theorem gap11_13_19_6_GL0h2_17 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 6) 28 3267 5320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_6_GL0h1_18 gap11_13_19_6_GL0h2_19

theorem gap11_13_19_6_GL0h2_15 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 6) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_6_GL0h1_16 gap11_13_19_6_GL0h2_17

theorem gap11_13_19_6_gtop_1 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_6_GL0h1_2 gap11_13_19_6_GL0h2_15

theorem gap11_13_19_6 : scanGap case11_13_19 6 = true := gap11_13_19_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_7_pl : PLift (scanGap case11_13_19 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_7 : scanGap case11_13_19 7 = true := gap11_13_19_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_8_pl : PLift (scanGap case11_13_19 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_8 : scanGap case11_13_19 8 = true := gap11_13_19_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 73359 134400) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_8 : testOdd (walkStepPred 18 11 1 73359 134400) 1 21 = true := gap11_13_19_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_13_pl : PLift (testOdd (walkStepPred 18 10 0 1687257 3225600) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_13 : testOdd (walkStepPred 18 10 0 1687257 3225600) 3 25 = true := gap11_13_19_18_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_18_pl : PLift (testOdd (walkStepPred 18 9 0 52304967 103219200) 62 75 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_18 : testOdd (walkStepPred 18 9 0 52304967 103219200) 62 75 = true := gap11_13_19_18_wo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_19_pl : PLift (testOdd (walkStepPred 18 9 0 52304967 103219200) 91 199 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_19 : testOdd (walkStepPred 18 9 0 52304967 103219200) 91 199 = true := gap11_13_19_18_wo_19_pl.down

theorem gap11_13_19_18_wc_20 : testOdd (walkStepPred 18 9 0 52304967 103219200) 153 75 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_18 gap11_13_19_18_wo_19

theorem gap11_13_19_18_wk_17 : walk 18 10 0 (31+2) 52304967 103219200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_20

theorem gap11_13_19_18_wh1_16 : (Nat.ble ((10^21-1)/31+1) 52304967 || walk 18 10 0 (31+2) 52304967 103219200) = true := or_right_true gap11_13_19_18_wk_17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wh2_21_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 52304967 103219200 3225600 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wh2_21 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 52304967 103219200 3225600 = true := gap11_13_19_18_wh2_21_pl.down

theorem gap11_13_19_18_wp31_15 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 1687257 3225600 3225600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_wh1_16 gap11_13_19_18_wh2_21

theorem gap11_13_19_18_wo_14 : testOdd (walkStepPred 18 10 0 1687257 3225600) 1 31 = true := testOdd_one (or_right_true gap11_13_19_18_wp31_15)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_22_pl : PLift (testOdd (walkStepPred 18 10 0 1687257 3225600) 23 33 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_22 : testOdd (walkStepPred 18 10 0 1687257 3225600) 23 33 = true := gap11_13_19_18_wo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_23_pl : PLift (testOdd (walkStepPred 18 10 0 1687257 3225600) 30 79 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_23 : testOdd (walkStepPred 18 10 0 1687257 3225600) 30 79 = true := gap11_13_19_18_wo_23_pl.down

theorem gap11_13_19_18_wc_24 : testOdd (walkStepPred 18 10 0 1687257 3225600) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_13 gap11_13_19_18_wo_14

theorem gap11_13_19_18_wc_25 : testOdd (walkStepPred 18 10 0 1687257 3225600) 27 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_24 gap11_13_19_18_wo_22

theorem gap11_13_19_18_wc_26 : testOdd (walkStepPred 18 10 0 1687257 3225600) 57 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_25 gap11_13_19_18_wo_23

theorem gap11_13_19_18_wk_12 : walk 18 11 0 (23+2) 1687257 3225600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_26

theorem gap11_13_19_18_wh1_11 : (Nat.ble ((10^21-1)/23+1) 1687257 || walk 18 11 0 (23+2) 1687257 3225600) = true := or_right_true gap11_13_19_18_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_30_pl : PLift (testOdd (walkStepPred 18 10 0 38806911 74323200) 24 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_30 : testOdd (walkStepPred 18 10 0 38806911 74323200) 24 25 = true := gap11_13_19_18_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_31_pl : PLift (testOdd (walkStepPred 18 10 0 38806911 74323200) 36 73 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_31 : testOdd (walkStepPred 18 10 0 38806911 74323200) 36 73 = true := gap11_13_19_18_wo_31_pl.down

theorem gap11_13_19_18_wc_32 : testOdd (walkStepPred 18 10 0 38806911 74323200) 60 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_30 gap11_13_19_18_wo_31

theorem gap11_13_19_18_wk_29 : walk 18 11 0 (23+2) 38806911 74323200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_32

theorem gap11_13_19_18_wh1_28 : (Nat.ble ((10^21-1)/23+1) 38806911 || walk 18 11 0 (23+2) 38806911 74323200) = true := or_right_true gap11_13_19_18_wk_29

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wh2_33_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 18 11 0 (23+2)) 28 38806911 74323200 134400 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wh2_33 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 0 (23+2)) 28 38806911 74323200 134400 = true := gap11_13_19_18_wh2_33_pl.down

theorem gap11_13_19_18_wh2_27 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 0 (23+2)) 29 1687257 3225600 134400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_wh1_28 gap11_13_19_18_wh2_33

theorem gap11_13_19_18_wp23_10 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 0 (23+2)) 30 73359 134400 134400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_wh1_11 gap11_13_19_18_wh2_27

theorem gap11_13_19_18_wo_9 : testOdd (walkStepPred 18 11 1 73359 134400) 1 23 = true := testOdd_one (or_right_true gap11_13_19_18_wp23_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_34_pl : PLift (testOdd (walkStepPred 18 11 1 73359 134400) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_34 : testOdd (walkStepPred 18 11 1 73359 134400) 2 25 = true := gap11_13_19_18_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_39_pl : PLift (testOdd (walkStepPred 18 10 0 2127411 4032000) 15 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_39 : testOdd (walkStepPred 18 10 0 2127411 4032000) 15 31 = true := gap11_13_19_18_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_40_pl : PLift (testOdd (walkStepPred 18 10 0 2127411 4032000) 40 61 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_40 : testOdd (walkStepPred 18 10 0 2127411 4032000) 40 61 = true := gap11_13_19_18_wo_40_pl.down

theorem gap11_13_19_18_wc_41 : testOdd (walkStepPred 18 10 0 2127411 4032000) 55 31 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_39 gap11_13_19_18_wo_40

theorem gap11_13_19_18_wk_38 : walk 18 11 0 (29+2) 2127411 4032000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_41

theorem gap11_13_19_18_wh1_37 : (Nat.ble ((10^21-1)/29+1) 2127411 || walk 18 11 0 (29+2) 2127411 4032000) = true := or_right_true gap11_13_19_18_wk_38

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wh2_42_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 29 2127411 4032000 134400 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wh2_42 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 29 2127411 4032000 134400 = true := gap11_13_19_18_wh2_42_pl.down

theorem gap11_13_19_18_wp29_36 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 0 (29+2)) 30 73359 134400 134400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_wh1_37 gap11_13_19_18_wh2_42

theorem gap11_13_19_18_wo_35 : testOdd (walkStepPred 18 11 1 73359 134400) 1 29 = true := testOdd_one (or_right_true gap11_13_19_18_wp29_36)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_47_pl : PLift (testOdd (walkStepPred 18 10 0 2274129 4300800) 17 33 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_47 : testOdd (walkStepPred 18 10 0 2274129 4300800) 17 33 = true := gap11_13_19_18_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_48_pl : PLift (testOdd (walkStepPred 18 10 0 2274129 4300800) 33 67 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_48 : testOdd (walkStepPred 18 10 0 2274129 4300800) 33 67 = true := gap11_13_19_18_wo_48_pl.down

theorem gap11_13_19_18_wc_49 : testOdd (walkStepPred 18 10 0 2274129 4300800) 50 33 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_47 gap11_13_19_18_wo_48

theorem gap11_13_19_18_wk_46 : walk 18 11 0 (31+2) 2274129 4300800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_49

theorem gap11_13_19_18_wh1_45 : (Nat.ble ((10^21-1)/31+1) 2274129 || walk 18 11 0 (31+2) 2274129 4300800) = true := or_right_true gap11_13_19_18_wk_46

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wh2_50_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 2274129 4300800 134400 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wh2_50 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 29 2274129 4300800 134400 = true := gap11_13_19_18_wh2_50_pl.down

theorem gap11_13_19_18_wp31_44 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 0 (31+2)) 30 73359 134400 134400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_wh1_45 gap11_13_19_18_wh2_50

theorem gap11_13_19_18_wo_43 : testOdd (walkStepPred 18 11 1 73359 134400) 1 31 = true := testOdd_one (or_right_true gap11_13_19_18_wp31_44)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_51_pl : PLift (testOdd (walkStepPred 18 11 1 73359 134400) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_51 : testOdd (walkStepPred 18 11 1 73359 134400) 7 33 = true := gap11_13_19_18_wo_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_52_pl : PLift (testOdd (walkStepPred 18 11 1 73359 134400) 7 47 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_52 : testOdd (walkStepPred 18 11 1 73359 134400) 7 47 = true := gap11_13_19_18_wo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_53_pl : PLift (testOdd (walkStepPred 18 11 1 73359 134400) 18 61 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_53 : testOdd (walkStepPred 18 11 1 73359 134400) 18 61 = true := gap11_13_19_18_wo_53_pl.down

theorem gap11_13_19_18_wc_54 : testOdd (walkStepPred 18 11 1 73359 134400) 2 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_8 gap11_13_19_18_wo_9

theorem gap11_13_19_18_wc_55 : testOdd (walkStepPred 18 11 1 73359 134400) 4 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_54 gap11_13_19_18_wo_34

theorem gap11_13_19_18_wc_56 : testOdd (walkStepPred 18 11 1 73359 134400) 5 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_55 gap11_13_19_18_wo_35

theorem gap11_13_19_18_wc_57 : testOdd (walkStepPred 18 11 1 73359 134400) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_56 gap11_13_19_18_wo_43

theorem gap11_13_19_18_wc_58 : testOdd (walkStepPred 18 11 1 73359 134400) 13 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_57 gap11_13_19_18_wo_51

theorem gap11_13_19_18_wc_59 : testOdd (walkStepPred 18 11 1 73359 134400) 20 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_58 gap11_13_19_18_wo_52

theorem gap11_13_19_18_wc_60 : testOdd (walkStepPred 18 11 1 73359 134400) 38 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wc_59 gap11_13_19_18_wo_53

theorem gap11_13_19_18_w12_7 : walk 18 12 1 (case11_13_19.v+2) 73359 134400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_60

theorem gap11_13_19_18_GL2h1_6 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 73359 || (gapBody3 case11_13_19 18) 73359 134400) = true := or_right_true (or_right_true gap11_13_19_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL2h1_62_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 1393821 || (gapBody3 case11_13_19 18) 1393821 2560320) = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL2h1_62 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 1393821 || (gapBody3 case11_13_19 18) 1393821 2560320) = true := gap11_13_19_18_GL2h1_62_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_66_pl : PLift (testOdd (walkStepPred 18 11 1 26482599 48652800) 20 21 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_66 : testOdd (walkStepPred 18 11 1 26482599 48652800) 20 21 = true := gap11_13_19_18_wo_66_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_67_pl : PLift (testOdd (walkStepPred 18 11 1 26482599 48652800) 15 61 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_67 : testOdd (walkStepPred 18 11 1 26482599 48652800) 15 61 = true := gap11_13_19_18_wo_67_pl.down

theorem gap11_13_19_18_wc_68 : testOdd (walkStepPred 18 11 1 26482599 48652800) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_66 gap11_13_19_18_wo_67

theorem gap11_13_19_18_w12_65 : walk 18 12 1 (case11_13_19.v+2) 26482599 48652800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_68

theorem gap11_13_19_18_GL2h1_64 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 26482599 || (gapBody3 case11_13_19 18) 26482599 48652800) = true := or_right_true (or_right_true gap11_13_19_18_w12_65)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL2h2_69_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 27 26482599 48652800 6720 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL2h2_69 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 27 26482599 48652800 6720 = true := gap11_13_19_18_GL2h2_69_pl.down

theorem gap11_13_19_18_GL2h2_63 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 28 1393821 2560320 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL2h1_64 gap11_13_19_18_GL2h2_69

theorem gap11_13_19_18_GL2h2_61 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 73359 134400 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL2h1_62 gap11_13_19_18_GL2h2_63

theorem gap11_13_19_18_GL2_5 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL2h1_6 gap11_13_19_18_GL2h2_61

theorem gap11_13_19_18_GL1h1_4 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 3861 || (gapV3 case11_13_19 18) 3861 6720) = true := or_right_true gap11_13_19_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL2h1_73_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 953667 || (gapBody3 case11_13_19 18) 953667 1756800) = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL2h1_73 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 953667 || (gapBody3 case11_13_19 18) 953667 1756800) = true := gap11_13_19_18_GL2h1_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL2h2_74_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 953667 1756800 87840 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL2h2_74 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 953667 1756800 87840 = true := gap11_13_19_18_GL2h2_74_pl.down

theorem gap11_13_19_18_GL2_72 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 30 50193 87840 87840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL2h1_73 gap11_13_19_18_GL2h2_74

theorem gap11_13_19_18_GL1h1_71 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 50193 || (gapV3 case11_13_19 18) 50193 87840) = true := or_right_true gap11_13_19_18_GL2_72

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_80_pl : PLift (testOdd (walkStepPred 18 11 1 12397671 22848000) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_80 : testOdd (walkStepPred 18 11 1 12397671 22848000) 5 21 = true := gap11_13_19_18_wo_80_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_81_pl : PLift (testOdd (walkStepPred 18 11 1 12397671 22848000) 30 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_81 : testOdd (walkStepPred 18 11 1 12397671 22848000) 30 31 = true := gap11_13_19_18_wo_81_pl.down

theorem gap11_13_19_18_wc_82 : testOdd (walkStepPred 18 11 1 12397671 22848000) 35 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_80 gap11_13_19_18_wo_81

theorem gap11_13_19_18_w12_79 : walk 18 12 1 (case11_13_19.v+2) 12397671 22848000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_82

theorem gap11_13_19_18_GL2h1_78 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 12397671 || (gapBody3 case11_13_19 18) 12397671 22848000) = true := or_right_true (or_right_true gap11_13_19_18_w12_79)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL2h2_83_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 12397671 22848000 1142400 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL2h2_83 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 12397671 22848000 1142400 = true := gap11_13_19_18_GL2h2_83_pl.down

theorem gap11_13_19_18_GL2_77 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 30 652509 1142400 1142400 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL2h1_78 gap11_13_19_18_GL2h2_83

theorem gap11_13_19_18_GL1h1_76 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 652509 || (gapV3 case11_13_19 18) 652509 1142400) = true := or_right_true gap11_13_19_18_GL2_77

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL1h2_84_pl : PLift (powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 27 652509 1142400 480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL1h2_84 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 27 652509 1142400 480 = true := gap11_13_19_18_GL1h2_84_pl.down

theorem gap11_13_19_18_GL1h2_75 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 28 50193 87840 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL1h1_76 gap11_13_19_18_GL1h2_84

theorem gap11_13_19_18_GL1h2_70 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 29 3861 6720 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL1h1_71 gap11_13_19_18_GL1h2_75

theorem gap11_13_19_18_GL1_3 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL1h1_4 gap11_13_19_18_GL1h2_70

theorem gap11_13_19_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 297 || (gapQ3 case11_13_19 18) 297 480) = true := or_right_true gap11_13_19_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL0h1_86_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 3267 || (gapQ3 case11_13_19 18) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL0h1_86 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 3267 || (gapQ3 case11_13_19 18) 3267 5320) = true := gap11_13_19_18_GL0h1_86_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_94_pl : PLift (testOdd (walkStepPred 18 11 1 8876439 16396800) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_94 : testOdd (walkStepPred 18 11 1 8876439 16396800) 5 21 = true := gap11_13_19_18_wo_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_wo_95_pl : PLift (testOdd (walkStepPred 18 11 1 8876439 16396800) 34 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_wo_95 : testOdd (walkStepPred 18 11 1 8876439 16396800) 34 31 = true := gap11_13_19_18_wo_95_pl.down

theorem gap11_13_19_18_wc_96 : testOdd (walkStepPred 18 11 1 8876439 16396800) 39 21 = true := testOdd_split_eq (by decide) (by decide) gap11_13_19_18_wo_94 gap11_13_19_18_wo_95

theorem gap11_13_19_18_w12_93 : walk 18 12 1 (case11_13_19.v+2) 8876439 16396800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_19_18_wc_96

theorem gap11_13_19_18_GL2h1_92 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 8876439 || (gapBody3 case11_13_19 18) 8876439 16396800) = true := or_right_true (or_right_true gap11_13_19_18_w12_93)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL2h2_97_pl : PLift (powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 8876439 16396800 819840 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL2h2_97 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 29 8876439 16396800 819840 = true := gap11_13_19_18_GL2h2_97_pl.down

theorem gap11_13_19_18_GL2_91 : powLoop case11_13_19.v ((10^21-1)/case11_13_19.v+1) (gapBody3 case11_13_19 18) 30 467181 819840 819840 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL2h1_92 gap11_13_19_18_GL2h2_97

theorem gap11_13_19_18_GL1h1_90 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 467181 || (gapV3 case11_13_19 18) 467181 819840) = true := or_right_true gap11_13_19_18_GL2_91

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL1h2_98_pl : PLift (powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 29 467181 819840 58560 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL1h2_98 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 29 467181 819840 58560 = true := gap11_13_19_18_GL1h2_98_pl.down

theorem gap11_13_19_18_GL1_89 : powLoop case11_13_19.q ((10^21-1)/case11_13_19.v+1) (gapV3 case11_13_19 18) 30 35937 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL1h1_90 gap11_13_19_18_GL1h2_98

theorem gap11_13_19_18_GL0h1_88 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 35937 || (gapQ3 case11_13_19 18) 35937 58560) = true := or_right_true gap11_13_19_18_GL1_89

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL0h1_100_pl : PLift ((Nat.ble ((10^21-1)/case11_13_19.v+1) 395307 || (gapQ3 case11_13_19 18) 395307 644200) = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL0h1_100 : (Nat.ble ((10^21-1)/case11_13_19.v+1) 395307 || (gapQ3 case11_13_19 18) 395307 644200) = true := gap11_13_19_18_GL0h1_100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_19_18_GL0h2_101_pl : PLift (powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 18) 26 395307 644200 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_19_18_GL0h2_101 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 18) 26 395307 644200 40 = true := gap11_13_19_18_GL0h2_101_pl.down

theorem gap11_13_19_18_GL0h2_99 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 18) 27 35937 58560 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL0h1_100 gap11_13_19_18_GL0h2_101

theorem gap11_13_19_18_GL0h2_87 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 18) 28 3267 5320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL0h1_88 gap11_13_19_18_GL0h2_99

theorem gap11_13_19_18_GL0h2_85 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 18) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL0h1_86 gap11_13_19_18_GL0h2_87

theorem gap11_13_19_18_gtop_1 : powLoop case11_13_19.p ((10^21-1)/case11_13_19.v+1) (gapQ3 case11_13_19 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_19_18_GL0h1_2 gap11_13_19_18_GL0h2_85

theorem gap11_13_19_18 : scanGap case11_13_19 18 = true := gap11_13_19_18_gtop_1

theorem scan11_13_19 : ScanOK case11_13_19 := ⟨boot11_13_19, fun z hz => by
  simp only [case11_13_19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_19_2
  · exact gap11_13_19_5
  · exact gap11_13_19_6
  · exact gap11_13_19_7
  · exact gap11_13_19_8
  · exact gap11_13_19_18
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_23_pl : PLift (Seeded case11_13_23) := ⟨
  start (g:=29) (k:=90) (n:=24906) (last:=33)
    (L:=[1, 3, 9, 11, 13, 23, 27, 33]) (D:=[39, 69, 99, 117, 143, 207, 253, 297, 299, 351, 429, 621, 759, 897, 1287, 2277, 2691, 3289, 3861, 6831]) (by decide +kernel)⟩
theorem seed11_13_23 : Seeded case11_13_23 := seed11_13_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_23_BL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 88803 || (bootBody3 case11_13_23) 88803 161280) = true) := ⟨by decide +kernel⟩
theorem boot11_13_23_BL2h1_6 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 88803 || (bootBody3 case11_13_23) 88803 161280) = true := boot11_13_23_BL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_23_BL2h2_7_pl : PLift (powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (bootBody3 case11_13_23) 29 88803 161280 6720 = true) := ⟨by decide +kernel⟩
theorem boot11_13_23_BL2h2_7 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (bootBody3 case11_13_23) 29 88803 161280 6720 = true := boot11_13_23_BL2h2_7_pl.down

theorem boot11_13_23_BL2_5 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (bootBody3 case11_13_23) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_23_BL2h1_6 boot11_13_23_BL2h2_7

theorem boot11_13_23_BL1h1_4 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 3861 || (bootV3 case11_13_23) 3861 6720) = true := or_right_true boot11_13_23_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_23_BL1h2_8_pl : PLift (powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (bootV3 case11_13_23) 29 3861 6720 480 = true) := ⟨by decide +kernel⟩
theorem boot11_13_23_BL1h2_8 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (bootV3 case11_13_23) 29 3861 6720 480 = true := boot11_13_23_BL1h2_8_pl.down

theorem boot11_13_23_BL1_3 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (bootV3 case11_13_23) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_23_BL1h1_4 boot11_13_23_BL1h2_8

theorem boot11_13_23_BL0h1_2 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 297 || (bootQ3 case11_13_23) 297 480) = true := or_right_true boot11_13_23_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_23_BL0h1_10_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 3267 || (bootQ3 case11_13_23) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem boot11_13_23_BL0h1_10 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 3267 || (bootQ3 case11_13_23) 3267 5320) = true := boot11_13_23_BL0h1_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_23_BL0h2_11_pl : PLift (powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (bootQ3 case11_13_23) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem boot11_13_23_BL0h2_11 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (bootQ3 case11_13_23) 28 3267 5320 40 = true := boot11_13_23_BL0h2_11_pl.down

theorem boot11_13_23_BL0h2_9 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (bootQ3 case11_13_23) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_23_BL0h1_10 boot11_13_23_BL0h2_11

theorem boot11_13_23_btop_1 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (bootQ3 case11_13_23) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_23_BL0h1_2 boot11_13_23_BL0h2_9

theorem boot11_13_23 : scanBoot case11_13_23 = true := boot11_13_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_2_pl : PLift (scanGap case11_13_23 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_2 : scanGap case11_13_23 2 = true := gap11_13_23_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_5_pl : PLift (scanGap case11_13_23 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_5 : scanGap case11_13_23 5 = true := gap11_13_23_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 297 || (gapQ3 case11_13_23 6) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_6_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 297 || (gapQ3 case11_13_23 6) 297 480) = true := gap11_13_23_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_6_GL2h1_8_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 976833 || (gapBody3 case11_13_23 6) 976833 1787520) = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_6_GL2h1_8 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 976833 || (gapBody3 case11_13_23 6) 976833 1787520) = true := gap11_13_23_6_GL2h1_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_6_GL2h2_9_pl : PLift (powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 6) 29 976833 1787520 74480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_6_GL2h2_9 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 6) 29 976833 1787520 74480 = true := gap11_13_23_6_GL2h2_9_pl.down

theorem gap11_13_23_6_GL2_7 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 6) 30 42471 74480 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_6_GL2h1_8 gap11_13_23_6_GL2h2_9

theorem gap11_13_23_6_GL1h1_6 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 42471 || (gapV3 case11_13_23 6) 42471 74480) = true := or_right_true gap11_13_23_6_GL2_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_6_GL1h2_10_pl : PLift (powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 6) 29 42471 74480 5320 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_6_GL1h2_10 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 6) 29 42471 74480 5320 = true := gap11_13_23_6_GL1h2_10_pl.down

theorem gap11_13_23_6_GL1_5 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 6) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_6_GL1h1_6 gap11_13_23_6_GL1h2_10

theorem gap11_13_23_6_GL0h1_4 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 3267 || (gapQ3 case11_13_23 6) 3267 5320) = true := or_right_true gap11_13_23_6_GL1_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_6_GL0h2_11_pl : PLift (powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 6) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_6_GL0h2_11 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 6) 28 3267 5320 40 = true := gap11_13_23_6_GL0h2_11_pl.down

theorem gap11_13_23_6_GL0h2_3 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 6) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_6_GL0h1_4 gap11_13_23_6_GL0h2_11

theorem gap11_13_23_6_gtop_1 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_6_GL0h1_2 gap11_13_23_6_GL0h2_3

theorem gap11_13_23_6 : scanGap case11_13_23 6 = true := gap11_13_23_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_7_pl : PLift (scanGap case11_13_23 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_7 : scanGap case11_13_23 7 = true := gap11_13_23_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_8_pl : PLift (scanGap case11_13_23 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_8 : scanGap case11_13_23 8 = true := gap11_13_23_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 88803 161280) 6 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_8 : testOdd (walkStepPred 18 11 1 88803 161280) 6 25 = true := gap11_13_23_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_9_pl : PLift (testOdd (walkStepPred 18 11 1 88803 161280) 26 37 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_9 : testOdd (walkStepPred 18 11 1 88803 161280) 26 37 = true := gap11_13_23_18_wo_9_pl.down

theorem gap11_13_23_18_wc_10 : testOdd (walkStepPred 18 11 1 88803 161280) 32 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_23_18_wo_8 gap11_13_23_18_wo_9

theorem gap11_13_23_18_w12_7 : walk 18 12 1 (case11_13_23.v+2) 88803 161280 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_23_18_wc_10

theorem gap11_13_23_18_GL2h1_6 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 88803 || (gapBody3 case11_13_23 18) 88803 161280) = true := or_right_true (or_right_true gap11_13_23_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_14_pl : PLift (testOdd (walkStepPred 18 11 1 2042469 3716160) 6 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_14 : testOdd (walkStepPred 18 11 1 2042469 3716160) 6 25 = true := gap11_13_23_18_wo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_15_pl : PLift (testOdd (walkStepPred 18 11 1 2042469 3716160) 24 37 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_15 : testOdd (walkStepPred 18 11 1 2042469 3716160) 24 37 = true := gap11_13_23_18_wo_15_pl.down

theorem gap11_13_23_18_wc_16 : testOdd (walkStepPred 18 11 1 2042469 3716160) 30 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_23_18_wo_14 gap11_13_23_18_wo_15

theorem gap11_13_23_18_w12_13 : walk 18 12 1 (case11_13_23.v+2) 2042469 3716160 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_23_18_wc_16

theorem gap11_13_23_18_GL2h1_12 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 2042469 || (gapBody3 case11_13_23 18) 2042469 3716160) = true := or_right_true (or_right_true gap11_13_23_18_w12_13)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL2h2_17_pl : PLift (powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 28 2042469 3716160 6720 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL2h2_17 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 28 2042469 3716160 6720 = true := gap11_13_23_18_GL2h2_17_pl.down

theorem gap11_13_23_18_GL2h2_11 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 29 88803 161280 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL2h1_12 gap11_13_23_18_GL2h2_17

theorem gap11_13_23_18_GL2_5 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL2h1_6 gap11_13_23_18_GL2h2_11

theorem gap11_13_23_18_GL1h1_4 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 3861 || (gapV3 case11_13_23 18) 3861 6720) = true := or_right_true gap11_13_23_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL1h1_19_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 50193 || (gapV3 case11_13_23 18) 50193 87840) = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL1h1_19 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 50193 || (gapV3 case11_13_23 18) 50193 87840) = true := gap11_13_23_18_GL1h1_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL1h2_20_pl : PLift (powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 28 50193 87840 480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL1h2_20 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 28 50193 87840 480 = true := gap11_13_23_18_GL1h2_20_pl.down

theorem gap11_13_23_18_GL1h2_18 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 29 3861 6720 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL1h1_19 gap11_13_23_18_GL1h2_20

theorem gap11_13_23_18_GL1_3 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL1h1_4 gap11_13_23_18_GL1h2_18

theorem gap11_13_23_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 297 || (gapQ3 case11_13_23 18) 297 480) = true := or_right_true gap11_13_23_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_28_pl : PLift (testOdd (walkStepPred 18 11 1 976833 1787520) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_28 : testOdd (walkStepPred 18 11 1 976833 1787520) 3 25 = true := gap11_13_23_18_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_29_pl : PLift (testOdd (walkStepPred 18 11 1 976833 1787520) 3 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_29 : testOdd (walkStepPred 18 11 1 976833 1787520) 3 31 = true := gap11_13_23_18_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_30_pl : PLift (testOdd (walkStepPred 18 11 1 976833 1787520) 23 37 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_30 : testOdd (walkStepPred 18 11 1 976833 1787520) 23 37 = true := gap11_13_23_18_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_31_pl : PLift (testOdd (walkStepPred 18 11 1 976833 1787520) 1 83 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_31 : testOdd (walkStepPred 18 11 1 976833 1787520) 1 83 = true := gap11_13_23_18_wo_31_pl.down

theorem gap11_13_23_18_wc_32 : testOdd (walkStepPred 18 11 1 976833 1787520) 6 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_23_18_wo_28 gap11_13_23_18_wo_29

theorem gap11_13_23_18_wc_33 : testOdd (walkStepPred 18 11 1 976833 1787520) 29 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_23_18_wc_32 gap11_13_23_18_wo_30

theorem gap11_13_23_18_wc_34 : testOdd (walkStepPred 18 11 1 976833 1787520) 30 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_23_18_wc_33 gap11_13_23_18_wo_31

theorem gap11_13_23_18_w12_27 : walk 18 12 1 (case11_13_23.v+2) 976833 1787520 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_23_18_wc_34

theorem gap11_13_23_18_GL2h1_26 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 976833 || (gapBody3 case11_13_23 18) 976833 1787520) = true := or_right_true (or_right_true gap11_13_23_18_w12_27)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_38_pl : PLift (testOdd (walkStepPred 18 11 1 22467159 41187440) 17 25 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_38 : testOdd (walkStepPred 18 11 1 22467159 41187440) 17 25 = true := gap11_13_23_18_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_wo_39_pl : PLift (testOdd (walkStepPred 18 11 1 22467159 41187440) 13 59 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_wo_39 : testOdd (walkStepPred 18 11 1 22467159 41187440) 13 59 = true := gap11_13_23_18_wo_39_pl.down

theorem gap11_13_23_18_wc_40 : testOdd (walkStepPred 18 11 1 22467159 41187440) 30 25 = true := testOdd_split_eq (by decide) (by decide) gap11_13_23_18_wo_38 gap11_13_23_18_wo_39

theorem gap11_13_23_18_w12_37 : walk 18 12 1 (case11_13_23.v+2) 22467159 41187440 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_23_18_wc_40

theorem gap11_13_23_18_GL2h1_36 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 22467159 || (gapBody3 case11_13_23 18) 22467159 41187440) = true := or_right_true (or_right_true gap11_13_23_18_w12_37)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL2h2_41_pl : PLift (powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 28 22467159 41187440 74480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL2h2_41 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 28 22467159 41187440 74480 = true := gap11_13_23_18_GL2h2_41_pl.down

theorem gap11_13_23_18_GL2h2_35 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 29 976833 1787520 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL2h1_36 gap11_13_23_18_GL2h2_41

theorem gap11_13_23_18_GL2_25 : powLoop case11_13_23.v ((10^21-1)/case11_13_23.v+1) (gapBody3 case11_13_23 18) 30 42471 74480 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL2h1_26 gap11_13_23_18_GL2h2_35

theorem gap11_13_23_18_GL1h1_24 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 42471 || (gapV3 case11_13_23 18) 42471 74480) = true := or_right_true gap11_13_23_18_GL2_25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL1h1_43_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 552123 || (gapV3 case11_13_23 18) 552123 973560) = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL1h1_43 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 552123 || (gapV3 case11_13_23 18) 552123 973560) = true := gap11_13_23_18_GL1h1_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL1h2_44_pl : PLift (powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 28 552123 973560 5320 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL1h2_44 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 28 552123 973560 5320 = true := gap11_13_23_18_GL1h2_44_pl.down

theorem gap11_13_23_18_GL1h2_42 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 29 42471 74480 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL1h1_43 gap11_13_23_18_GL1h2_44

theorem gap11_13_23_18_GL1_23 : powLoop case11_13_23.q ((10^21-1)/case11_13_23.v+1) (gapV3 case11_13_23 18) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL1h1_24 gap11_13_23_18_GL1h2_42

theorem gap11_13_23_18_GL0h1_22 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 3267 || (gapQ3 case11_13_23 18) 3267 5320) = true := or_right_true gap11_13_23_18_GL1_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL0h1_46_pl : PLift ((Nat.ble ((10^21-1)/case11_13_23.v+1) 35937 || (gapQ3 case11_13_23 18) 35937 58560) = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL0h1_46 : (Nat.ble ((10^21-1)/case11_13_23.v+1) 35937 || (gapQ3 case11_13_23 18) 35937 58560) = true := gap11_13_23_18_GL0h1_46_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_18_GL0h2_47_pl : PLift (powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 18) 27 35937 58560 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_18_GL0h2_47 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 18) 27 35937 58560 40 = true := gap11_13_23_18_GL0h2_47_pl.down

theorem gap11_13_23_18_GL0h2_45 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 18) 28 3267 5320 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL0h1_46 gap11_13_23_18_GL0h2_47

theorem gap11_13_23_18_GL0h2_21 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 18) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL0h1_22 gap11_13_23_18_GL0h2_45

theorem gap11_13_23_18_gtop_1 : powLoop case11_13_23.p ((10^21-1)/case11_13_23.v+1) (gapQ3 case11_13_23 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_23_18_GL0h1_2 gap11_13_23_18_GL0h2_21

theorem gap11_13_23_18 : scanGap case11_13_23 18 = true := gap11_13_23_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_19_pl : PLift (scanGap case11_13_23 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_19 : scanGap case11_13_23 19 = true := gap11_13_23_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_23_29_pl : PLift (scanGap case11_13_23 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_23_29 : scanGap case11_13_23 29 = true := gap11_13_23_29_pl.down

theorem scan11_13_23 : ScanOK case11_13_23 := ⟨boot11_13_23, fun z hz => by
  simp only [case11_13_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_23_2
  · exact gap11_13_23_5
  · exact gap11_13_23_6
  · exact gap11_13_23_7
  · exact gap11_13_23_8
  · exact gap11_13_23_18
  · exact gap11_13_23_19
  · exact gap11_13_23_29
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_29_pl : PLift (Seeded case11_13_29) := ⟨
  start (g:=35) (k:=90) (n:=29652) (last:=33)
    (L:=[1, 3, 9, 11, 13, 27, 29, 33]) (D:=[39, 87, 99, 117, 143, 261, 297, 319, 351, 377, 429, 783, 957, 1131, 1287, 2871, 3393, 3861, 4147, 8613]) (by decide +kernel)⟩
theorem seed11_13_29 : Seeded case11_13_29 := seed11_13_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_29_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_29.v+1) 297 || (bootQ3 case11_13_29) 297 480) = true) := ⟨by decide +kernel⟩
theorem boot11_13_29_BL0h1_2 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 297 || (bootQ3 case11_13_29) 297 480) = true := boot11_13_29_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_29_BL0h2_3_pl : PLift (powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (bootQ3 case11_13_29) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem boot11_13_29_BL0h2_3 : powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (bootQ3 case11_13_29) 29 297 480 40 = true := boot11_13_29_BL0h2_3_pl.down

theorem boot11_13_29_btop_1 : powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (bootQ3 case11_13_29) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_29_BL0h1_2 boot11_13_29_BL0h2_3

theorem boot11_13_29 : scanBoot case11_13_29 = true := boot11_13_29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_2_pl : PLift (scanGap case11_13_29 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_2 : scanGap case11_13_29 2 = true := gap11_13_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_5_pl : PLift (scanGap case11_13_29 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_5 : scanGap case11_13_29 5 = true := gap11_13_29_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_6_pl : PLift (scanGap case11_13_29 6 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_6 : scanGap case11_13_29 6 = true := gap11_13_29_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_7_pl : PLift (scanGap case11_13_29 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_7 : scanGap case11_13_29 7 = true := gap11_13_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_8_pl : PLift (scanGap case11_13_29 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_8 : scanGap case11_13_29 8 = true := gap11_13_29_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_GL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case11_13_29.v+1) 111969 || (gapBody3 case11_13_29 18) 111969 201600) = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_GL2h1_6 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 111969 || (gapBody3 case11_13_29 18) 111969 201600) = true := gap11_13_29_18_GL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_GL2h2_7_pl : PLift (powLoop case11_13_29.v ((10^21-1)/case11_13_29.v+1) (gapBody3 case11_13_29 18) 29 111969 201600 6720 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_GL2h2_7 : powLoop case11_13_29.v ((10^21-1)/case11_13_29.v+1) (gapBody3 case11_13_29 18) 29 111969 201600 6720 = true := gap11_13_29_18_GL2h2_7_pl.down

theorem gap11_13_29_18_GL2_5 : powLoop case11_13_29.v ((10^21-1)/case11_13_29.v+1) (gapBody3 case11_13_29 18) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_29_18_GL2h1_6 gap11_13_29_18_GL2h2_7

theorem gap11_13_29_18_GL1h1_4 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 3861 || (gapV3 case11_13_29 18) 3861 6720) = true := or_right_true gap11_13_29_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_GL1h2_8_pl : PLift (powLoop case11_13_29.q ((10^21-1)/case11_13_29.v+1) (gapV3 case11_13_29 18) 29 3861 6720 480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_GL1h2_8 : powLoop case11_13_29.q ((10^21-1)/case11_13_29.v+1) (gapV3 case11_13_29 18) 29 3861 6720 480 = true := gap11_13_29_18_GL1h2_8_pl.down

theorem gap11_13_29_18_GL1_3 : powLoop case11_13_29.q ((10^21-1)/case11_13_29.v+1) (gapV3 case11_13_29 18) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_29_18_GL1h1_4 gap11_13_29_18_GL1h2_8

theorem gap11_13_29_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 297 || (gapQ3 case11_13_29 18) 297 480) = true := or_right_true gap11_13_29_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_wo_16_pl : PLift (testOdd (walkStepPred 18 11 1 1231659 2234400) 5 31 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_wo_16 : testOdd (walkStepPred 18 11 1 1231659 2234400) 5 31 = true := gap11_13_29_18_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_wo_17_pl : PLift (testOdd (walkStepPred 18 11 1 1231659 2234400) 18 41 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_wo_17 : testOdd (walkStepPred 18 11 1 1231659 2234400) 18 41 = true := gap11_13_29_18_wo_17_pl.down

theorem gap11_13_29_18_wc_18 : testOdd (walkStepPred 18 11 1 1231659 2234400) 23 31 = true := testOdd_split_eq (by decide) (by decide) gap11_13_29_18_wo_16 gap11_13_29_18_wo_17

theorem gap11_13_29_18_w12_15 : walk 18 12 1 (case11_13_29.v+2) 1231659 2234400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_29_18_wc_18

theorem gap11_13_29_18_GL2h1_14 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 1231659 || (gapBody3 case11_13_29 18) 1231659 2234400) = true := or_right_true (or_right_true gap11_13_29_18_w12_15)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_GL2h2_19_pl : PLift (powLoop case11_13_29.v ((10^21-1)/case11_13_29.v+1) (gapBody3 case11_13_29 18) 29 1231659 2234400 74480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_GL2h2_19 : powLoop case11_13_29.v ((10^21-1)/case11_13_29.v+1) (gapBody3 case11_13_29 18) 29 1231659 2234400 74480 = true := gap11_13_29_18_GL2h2_19_pl.down

theorem gap11_13_29_18_GL2_13 : powLoop case11_13_29.v ((10^21-1)/case11_13_29.v+1) (gapBody3 case11_13_29 18) 30 42471 74480 74480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_29_18_GL2h1_14 gap11_13_29_18_GL2h2_19

theorem gap11_13_29_18_GL1h1_12 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 42471 || (gapV3 case11_13_29 18) 42471 74480) = true := or_right_true gap11_13_29_18_GL2_13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_GL1h2_20_pl : PLift (powLoop case11_13_29.q ((10^21-1)/case11_13_29.v+1) (gapV3 case11_13_29 18) 29 42471 74480 5320 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_GL1h2_20 : powLoop case11_13_29.q ((10^21-1)/case11_13_29.v+1) (gapV3 case11_13_29 18) 29 42471 74480 5320 = true := gap11_13_29_18_GL1h2_20_pl.down

theorem gap11_13_29_18_GL1_11 : powLoop case11_13_29.q ((10^21-1)/case11_13_29.v+1) (gapV3 case11_13_29 18) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_29_18_GL1h1_12 gap11_13_29_18_GL1h2_20

theorem gap11_13_29_18_GL0h1_10 : (Nat.ble ((10^21-1)/case11_13_29.v+1) 3267 || (gapQ3 case11_13_29 18) 3267 5320) = true := or_right_true gap11_13_29_18_GL1_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_18_GL0h2_21_pl : PLift (powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (gapQ3 case11_13_29 18) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_18_GL0h2_21 : powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (gapQ3 case11_13_29 18) 28 3267 5320 40 = true := gap11_13_29_18_GL0h2_21_pl.down

theorem gap11_13_29_18_GL0h2_9 : powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (gapQ3 case11_13_29 18) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_29_18_GL0h1_10 gap11_13_29_18_GL0h2_21

theorem gap11_13_29_18_gtop_1 : powLoop case11_13_29.p ((10^21-1)/case11_13_29.v+1) (gapQ3 case11_13_29 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_29_18_GL0h1_2 gap11_13_29_18_GL0h2_9

theorem gap11_13_29_18 : scanGap case11_13_29 18 = true := gap11_13_29_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_19_pl : PLift (scanGap case11_13_29 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_19 : scanGap case11_13_29 19 = true := gap11_13_29_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_29_35_pl : PLift (scanGap case11_13_29 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_29_35 : scanGap case11_13_29 35 = true := gap11_13_29_35_pl.down

theorem scan11_13_29 : ScanOK case11_13_29 := ⟨boot11_13_29, fun z hz => by
  simp only [case11_13_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_29_2
  · exact gap11_13_29_5
  · exact gap11_13_29_6
  · exact gap11_13_29_7
  · exact gap11_13_29_8
  · exact gap11_13_29_18
  · exact gap11_13_29_19
  · exact gap11_13_29_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_31_pl : PLift (Seeded case11_13_31) := ⟨
  start (g:=29) (k:=65) (n:=31242) (last:=31)
    (L:=[1, 3, 9, 11, 13, 27, 31]) (D:=[33, 39, 93, 99, 117, 143, 279, 297, 341, 351, 403, 429, 837, 1023, 1209, 1287, 3069, 3627, 3861, 4433, 9207]) (by decide +kernel)⟩
theorem seed11_13_31 : Seeded case11_13_31 := seed11_13_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_31_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_31.v+1) 297 || (bootQ3 case11_13_31) 297 480) = true) := ⟨by decide +kernel⟩
theorem boot11_13_31_BL0h1_2 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 297 || (bootQ3 case11_13_31) 297 480) = true := boot11_13_31_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_31_BL0h2_3_pl : PLift (powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (bootQ3 case11_13_31) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem boot11_13_31_BL0h2_3 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (bootQ3 case11_13_31) 29 297 480 40 = true := boot11_13_31_BL0h2_3_pl.down

theorem boot11_13_31_btop_1 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (bootQ3 case11_13_31) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_13_31_BL0h1_2 boot11_13_31_BL0h2_3

theorem boot11_13_31 : scanBoot case11_13_31 = true := boot11_13_31_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_2_pl : PLift (scanGap case11_13_31 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_2 : scanGap case11_13_31 2 = true := gap11_13_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_5_pl : PLift (scanGap case11_13_31 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_5 : scanGap case11_13_31 5 = true := gap11_13_31_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_31.v+1) 297 || (gapQ3 case11_13_31 6) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_6_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 297 || (gapQ3 case11_13_31 6) 297 480) = true := gap11_13_31_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_6_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case11_13_31.v+1) 3267 || (gapQ3 case11_13_31 6) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_6_GL0h1_4 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 3267 || (gapQ3 case11_13_31 6) 3267 5320) = true := gap11_13_31_6_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_6_GL0h2_5_pl : PLift (powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 6) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_6_GL0h2_5 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 6) 28 3267 5320 40 = true := gap11_13_31_6_GL0h2_5_pl.down

theorem gap11_13_31_6_GL0h2_3 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 6) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_6_GL0h1_4 gap11_13_31_6_GL0h2_5

theorem gap11_13_31_6_gtop_1 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_6_GL0h1_2 gap11_13_31_6_GL0h2_3

theorem gap11_13_31_6 : scanGap case11_13_31 6 = true := gap11_13_31_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_7_pl : PLift (scanGap case11_13_31 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_7 : scanGap case11_13_31 7 = true := gap11_13_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_8_pl : PLift (scanGap case11_13_31 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_8 : scanGap case11_13_31 8 = true := gap11_13_31_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_wo_8_pl : PLift (testOdd (walkStepPred 18 11 1 119691 215040) 17 33 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_wo_8 : testOdd (walkStepPred 18 11 1 119691 215040) 17 33 = true := gap11_13_31_18_wo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_wo_9_pl : PLift (testOdd (walkStepPred 18 11 1 119691 215040) 7 67 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_wo_9 : testOdd (walkStepPred 18 11 1 119691 215040) 7 67 = true := gap11_13_31_18_wo_9_pl.down

theorem gap11_13_31_18_wc_10 : testOdd (walkStepPred 18 11 1 119691 215040) 24 33 = true := testOdd_split_eq (by decide) (by decide) gap11_13_31_18_wo_8 gap11_13_31_18_wo_9

theorem gap11_13_31_18_w12_7 : walk 18 12 1 (case11_13_31.v+2) 119691 215040 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11_13_31_18_wc_10

theorem gap11_13_31_18_GL2h1_6 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 119691 || (gapBody3 case11_13_31 18) 119691 215040) = true := or_right_true (or_right_true gap11_13_31_18_w12_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_GL2h2_11_pl : PLift (powLoop case11_13_31.v ((10^21-1)/case11_13_31.v+1) (gapBody3 case11_13_31 18) 29 119691 215040 6720 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_GL2h2_11 : powLoop case11_13_31.v ((10^21-1)/case11_13_31.v+1) (gapBody3 case11_13_31 18) 29 119691 215040 6720 = true := gap11_13_31_18_GL2h2_11_pl.down

theorem gap11_13_31_18_GL2_5 : powLoop case11_13_31.v ((10^21-1)/case11_13_31.v+1) (gapBody3 case11_13_31 18) 30 3861 6720 6720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_18_GL2h1_6 gap11_13_31_18_GL2h2_11

theorem gap11_13_31_18_GL1h1_4 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 3861 || (gapV3 case11_13_31 18) 3861 6720) = true := or_right_true gap11_13_31_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_GL1h2_12_pl : PLift (powLoop case11_13_31.q ((10^21-1)/case11_13_31.v+1) (gapV3 case11_13_31 18) 29 3861 6720 480 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_GL1h2_12 : powLoop case11_13_31.q ((10^21-1)/case11_13_31.v+1) (gapV3 case11_13_31 18) 29 3861 6720 480 = true := gap11_13_31_18_GL1h2_12_pl.down

theorem gap11_13_31_18_GL1_3 : powLoop case11_13_31.q ((10^21-1)/case11_13_31.v+1) (gapV3 case11_13_31 18) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_18_GL1h1_4 gap11_13_31_18_GL1h2_12

theorem gap11_13_31_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 297 || (gapQ3 case11_13_31 18) 297 480) = true := or_right_true gap11_13_31_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_GL1h1_16_pl : PLift ((Nat.ble ((10^21-1)/case11_13_31.v+1) 42471 || (gapV3 case11_13_31 18) 42471 74480) = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_GL1h1_16 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 42471 || (gapV3 case11_13_31 18) 42471 74480) = true := gap11_13_31_18_GL1h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_GL1h2_17_pl : PLift (powLoop case11_13_31.q ((10^21-1)/case11_13_31.v+1) (gapV3 case11_13_31 18) 29 42471 74480 5320 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_GL1h2_17 : powLoop case11_13_31.q ((10^21-1)/case11_13_31.v+1) (gapV3 case11_13_31 18) 29 42471 74480 5320 = true := gap11_13_31_18_GL1h2_17_pl.down

theorem gap11_13_31_18_GL1_15 : powLoop case11_13_31.q ((10^21-1)/case11_13_31.v+1) (gapV3 case11_13_31 18) 30 3267 5320 5320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_18_GL1h1_16 gap11_13_31_18_GL1h2_17

theorem gap11_13_31_18_GL0h1_14 : (Nat.ble ((10^21-1)/case11_13_31.v+1) 3267 || (gapQ3 case11_13_31 18) 3267 5320) = true := or_right_true gap11_13_31_18_GL1_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_18_GL0h2_18_pl : PLift (powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 18) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_18_GL0h2_18 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 18) 28 3267 5320 40 = true := gap11_13_31_18_GL0h2_18_pl.down

theorem gap11_13_31_18_GL0h2_13 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 18) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_18_GL0h1_14 gap11_13_31_18_GL0h2_18

theorem gap11_13_31_18_gtop_1 : powLoop case11_13_31.p ((10^21-1)/case11_13_31.v+1) (gapQ3 case11_13_31 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_31_18_GL0h1_2 gap11_13_31_18_GL0h2_13

theorem gap11_13_31_18 : scanGap case11_13_31 18 = true := gap11_13_31_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_19_pl : PLift (scanGap case11_13_31 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_19 : scanGap case11_13_31 19 = true := gap11_13_31_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_31_29_pl : PLift (scanGap case11_13_31 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_31_29 : scanGap case11_13_31 29 = true := gap11_13_31_29_pl.down

theorem scan11_13_31 : ScanOK case11_13_31 := ⟨boot11_13_31, fun z hz => by
  simp only [case11_13_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_31_2
  · exact gap11_13_31_5
  · exact gap11_13_31_6
  · exact gap11_13_31_7
  · exact gap11_13_31_8
  · exact gap11_13_31_18
  · exact gap11_13_31_19
  · exact gap11_13_31_29
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_37_pl : PLift (Seeded case11_13_37) := ⟨
  start (g:=35) (k:=98) (n:=35988) (last:=37)
    (L:=[1, 3, 9, 11, 13, 27, 33, 37]) (D:=[39, 99, 111, 117, 143, 297, 333, 351, 407, 429, 481, 999, 1221, 1287, 1443, 3663, 3861, 4329, 5291, 10989]) (by decide +kernel)⟩
theorem seed11_13_37 : Seeded case11_13_37 := seed11_13_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_37_pl : PLift (scanBoot case11_13_37 = true) := ⟨by decide +kernel⟩
theorem boot11_13_37 : scanBoot case11_13_37 = true := boot11_13_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_2_pl : PLift (scanGap case11_13_37 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_2 : scanGap case11_13_37 2 = true := gap11_13_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_5_pl : PLift (scanGap case11_13_37 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_5 : scanGap case11_13_37 5 = true := gap11_13_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_37.v+1) 297 || (gapQ3 case11_13_37 6) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_6_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_37.v+1) 297 || (gapQ3 case11_13_37 6) 297 480) = true := gap11_13_37_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_6_GL0h2_3_pl : PLift (powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 6) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_6_GL0h2_3 : powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 6) 29 297 480 40 = true := gap11_13_37_6_GL0h2_3_pl.down

theorem gap11_13_37_6_gtop_1 : powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_37_6_GL0h1_2 gap11_13_37_6_GL0h2_3

theorem gap11_13_37_6 : scanGap case11_13_37 6 = true := gap11_13_37_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_7_pl : PLift (scanGap case11_13_37 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_7 : scanGap case11_13_37 7 = true := gap11_13_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_8_pl : PLift (scanGap case11_13_37 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_8 : scanGap case11_13_37 8 = true := gap11_13_37_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_37.v+1) 297 || (gapQ3 case11_13_37 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_37.v+1) 297 || (gapQ3 case11_13_37 18) 297 480) = true := gap11_13_37_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_18_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case11_13_37.v+1) 3267 || (gapQ3 case11_13_37 18) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_18_GL0h1_4 : (Nat.ble ((10^21-1)/case11_13_37.v+1) 3267 || (gapQ3 case11_13_37 18) 3267 5320) = true := gap11_13_37_18_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_18_GL0h2_5_pl : PLift (powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 18) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_18_GL0h2_5 : powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 18) 28 3267 5320 40 = true := gap11_13_37_18_GL0h2_5_pl.down

theorem gap11_13_37_18_GL0h2_3 : powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 18) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_37_18_GL0h1_4 gap11_13_37_18_GL0h2_5

theorem gap11_13_37_18_gtop_1 : powLoop case11_13_37.p ((10^21-1)/case11_13_37.v+1) (gapQ3 case11_13_37 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_37_18_GL0h1_2 gap11_13_37_18_GL0h2_3

theorem gap11_13_37_18 : scanGap case11_13_37 18 = true := gap11_13_37_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_19_pl : PLift (scanGap case11_13_37 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_19 : scanGap case11_13_37 19 = true := gap11_13_37_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_29_pl : PLift (scanGap case11_13_37 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_29 : scanGap case11_13_37 29 = true := gap11_13_37_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_32_pl : PLift (scanGap case11_13_37 32 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_32 : scanGap case11_13_37 32 = true := gap11_13_37_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_37_35_pl : PLift (scanGap case11_13_37 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_37_35 : scanGap case11_13_37 35 = true := gap11_13_37_35_pl.down

theorem scan11_13_37 : ScanOK case11_13_37 := ⟨boot11_13_37, fun z hz => by
  simp only [case11_13_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_37_2
  · exact gap11_13_37_5
  · exact gap11_13_37_6
  · exact gap11_13_37_7
  · exact gap11_13_37_8
  · exact gap11_13_37_18
  · exact gap11_13_37_19
  · exact gap11_13_37_29
  · exact gap11_13_37_32
  · exact gap11_13_37_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_41_pl : PLift (Seeded case11_13_41) := ⟨
  start (g:=35) (k:=141) (n:=53547) (last:=41)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 41]) (D:=[99, 117, 123, 143, 297, 351, 369, 429, 451, 533, 1107, 1287, 1353, 1599, 3861, 4059, 4797, 5863, 12177, 14391]) (by decide +kernel)⟩
theorem seed11_13_41 : Seeded case11_13_41 := seed11_13_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_41_pl : PLift (scanBoot case11_13_41 = true) := ⟨by decide +kernel⟩
theorem boot11_13_41 : scanBoot case11_13_41 = true := boot11_13_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_2_pl : PLift (scanGap case11_13_41 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_2 : scanGap case11_13_41 2 = true := gap11_13_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_5_pl : PLift (scanGap case11_13_41 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_5 : scanGap case11_13_41 5 = true := gap11_13_41_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_6_pl : PLift (scanGap case11_13_41 6 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_6 : scanGap case11_13_41 6 = true := gap11_13_41_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_7_pl : PLift (scanGap case11_13_41 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_7 : scanGap case11_13_41 7 = true := gap11_13_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_8_pl : PLift (scanGap case11_13_41 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_8 : scanGap case11_13_41 8 = true := gap11_13_41_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_13_41.v+1) 297 || (gapQ3 case11_13_41 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_13_41.v+1) 297 || (gapQ3 case11_13_41 18) 297 480) = true := gap11_13_41_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_18_GL0h2_3_pl : PLift (powLoop case11_13_41.p ((10^21-1)/case11_13_41.v+1) (gapQ3 case11_13_41 18) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_18_GL0h2_3 : powLoop case11_13_41.p ((10^21-1)/case11_13_41.v+1) (gapQ3 case11_13_41 18) 29 297 480 40 = true := gap11_13_41_18_GL0h2_3_pl.down

theorem gap11_13_41_18_gtop_1 : powLoop case11_13_41.p ((10^21-1)/case11_13_41.v+1) (gapQ3 case11_13_41 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_13_41_18_GL0h1_2 gap11_13_41_18_GL0h2_3

theorem gap11_13_41_18 : scanGap case11_13_41 18 = true := gap11_13_41_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_19_pl : PLift (scanGap case11_13_41 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_19 : scanGap case11_13_41 19 = true := gap11_13_41_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_29_pl : PLift (scanGap case11_13_41 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_29 : scanGap case11_13_41 29 = true := gap11_13_41_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_32_pl : PLift (scanGap case11_13_41 32 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_32 : scanGap case11_13_41 32 = true := gap11_13_41_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_41_35_pl : PLift (scanGap case11_13_41 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_41_35 : scanGap case11_13_41 35 = true := gap11_13_41_35_pl.down

theorem scan11_13_41 : ScanOK case11_13_41 := ⟨boot11_13_41, fun z hz => by
  simp only [case11_13_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_41_2
  · exact gap11_13_41_5
  · exact gap11_13_41_6
  · exact gap11_13_41_7
  · exact gap11_13_41_8
  · exact gap11_13_41_18
  · exact gap11_13_41_19
  · exact gap11_13_41_29
  · exact gap11_13_41_32
  · exact gap11_13_41_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_43_pl : PLift (Seeded case11_13_43) := ⟨
  start (g:=35) (k:=143) (n:=55833) (last:=43)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 43]) (D:=[99, 117, 129, 143, 297, 351, 387, 429, 473, 559, 1161, 1287, 1419, 1677, 3861, 4257, 5031, 6149, 12771, 15093]) (by decide +kernel)⟩
theorem seed11_13_43 : Seeded case11_13_43 := seed11_13_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_43_pl : PLift (scanBoot case11_13_43 = true) := ⟨by decide +kernel⟩
theorem boot11_13_43 : scanBoot case11_13_43 = true := boot11_13_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_2_pl : PLift (scanGap case11_13_43 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_2 : scanGap case11_13_43 2 = true := gap11_13_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_5_pl : PLift (scanGap case11_13_43 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_5 : scanGap case11_13_43 5 = true := gap11_13_43_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_6_pl : PLift (scanGap case11_13_43 6 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_6 : scanGap case11_13_43 6 = true := gap11_13_43_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_7_pl : PLift (scanGap case11_13_43 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_7 : scanGap case11_13_43 7 = true := gap11_13_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_8_pl : PLift (scanGap case11_13_43 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_8 : scanGap case11_13_43 8 = true := gap11_13_43_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_18_pl : PLift (scanGap case11_13_43 18 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_18 : scanGap case11_13_43 18 = true := gap11_13_43_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_19_pl : PLift (scanGap case11_13_43 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_19 : scanGap case11_13_43 19 = true := gap11_13_43_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_29_pl : PLift (scanGap case11_13_43 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_29 : scanGap case11_13_43 29 = true := gap11_13_43_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_32_pl : PLift (scanGap case11_13_43 32 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_32 : scanGap case11_13_43 32 = true := gap11_13_43_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_43_35_pl : PLift (scanGap case11_13_43 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_43_35 : scanGap case11_13_43 35 = true := gap11_13_43_35_pl.down

theorem scan11_13_43 : ScanOK case11_13_43 := ⟨boot11_13_43, fun z hz => by
  simp only [case11_13_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_43_2
  · exact gap11_13_43_5
  · exact gap11_13_43_6
  · exact gap11_13_43_7
  · exact gap11_13_43_8
  · exact gap11_13_43_18
  · exact gap11_13_43_19
  · exact gap11_13_43_29
  · exact gap11_13_43_32
  · exact gap11_13_43_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_47_pl : PLift (Seeded case11_13_47) := ⟨
  start (g:=35) (k:=147) (n:=60405) (last:=47)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 47]) (D:=[99, 117, 141, 143, 297, 351, 423, 429, 517, 611, 1269, 1287, 1551, 1833, 3861, 4653, 5499, 6721, 13959, 16497]) (by decide +kernel)⟩
theorem seed11_13_47 : Seeded case11_13_47 := seed11_13_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_47_pl : PLift (scanBoot case11_13_47 = true) := ⟨by decide +kernel⟩
theorem boot11_13_47 : scanBoot case11_13_47 = true := boot11_13_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_2_pl : PLift (scanGap case11_13_47 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_2 : scanGap case11_13_47 2 = true := gap11_13_47_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_5_pl : PLift (scanGap case11_13_47 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_5 : scanGap case11_13_47 5 = true := gap11_13_47_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_6_pl : PLift (scanGap case11_13_47 6 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_6 : scanGap case11_13_47 6 = true := gap11_13_47_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_7_pl : PLift (scanGap case11_13_47 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_7 : scanGap case11_13_47 7 = true := gap11_13_47_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_8_pl : PLift (scanGap case11_13_47 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_8 : scanGap case11_13_47 8 = true := gap11_13_47_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_18_pl : PLift (scanGap case11_13_47 18 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_18 : scanGap case11_13_47 18 = true := gap11_13_47_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_19_pl : PLift (scanGap case11_13_47 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_19 : scanGap case11_13_47 19 = true := gap11_13_47_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_29_pl : PLift (scanGap case11_13_47 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_29 : scanGap case11_13_47 29 = true := gap11_13_47_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_32_pl : PLift (scanGap case11_13_47 32 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_32 : scanGap case11_13_47 32 = true := gap11_13_47_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_47_35_pl : PLift (scanGap case11_13_47 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_47_35 : scanGap case11_13_47 35 = true := gap11_13_47_35_pl.down

theorem scan11_13_47 : ScanOK case11_13_47 := ⟨boot11_13_47, fun z hz => by
  simp only [case11_13_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_47_2
  · exact gap11_13_47_5
  · exact gap11_13_47_6
  · exact gap11_13_47_7
  · exact gap11_13_47_8
  · exact gap11_13_47_18
  · exact gap11_13_47_19
  · exact gap11_13_47_29
  · exact gap11_13_47_32
  · exact gap11_13_47_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_13_53_pl : PLift (Seeded case11_13_53) := ⟨
  start (g:=35) (k:=153) (n:=67263) (last:=53)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 53]) (D:=[99, 117, 143, 159, 297, 351, 429, 477, 583, 689, 1287, 1431, 1749, 2067, 3861, 5247, 6201, 7579, 15741, 18603]) (by decide +kernel)⟩
theorem seed11_13_53 : Seeded case11_13_53 := seed11_13_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_13_53_pl : PLift (scanBoot case11_13_53 = true) := ⟨by decide +kernel⟩
theorem boot11_13_53 : scanBoot case11_13_53 = true := boot11_13_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_2_pl : PLift (scanGap case11_13_53 2 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_2 : scanGap case11_13_53 2 = true := gap11_13_53_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_5_pl : PLift (scanGap case11_13_53 5 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_5 : scanGap case11_13_53 5 = true := gap11_13_53_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_6_pl : PLift (scanGap case11_13_53 6 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_6 : scanGap case11_13_53 6 = true := gap11_13_53_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_7_pl : PLift (scanGap case11_13_53 7 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_7 : scanGap case11_13_53 7 = true := gap11_13_53_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_8_pl : PLift (scanGap case11_13_53 8 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_8 : scanGap case11_13_53 8 = true := gap11_13_53_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_18_pl : PLift (scanGap case11_13_53 18 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_18 : scanGap case11_13_53 18 = true := gap11_13_53_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_19_pl : PLift (scanGap case11_13_53 19 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_19 : scanGap case11_13_53 19 = true := gap11_13_53_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_29_pl : PLift (scanGap case11_13_53 29 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_29 : scanGap case11_13_53 29 = true := gap11_13_53_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_32_pl : PLift (scanGap case11_13_53 32 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_32 : scanGap case11_13_53 32 = true := gap11_13_53_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_13_53_35_pl : PLift (scanGap case11_13_53 35 = true) := ⟨by decide +kernel⟩
theorem gap11_13_53_35 : scanGap case11_13_53 35 = true := gap11_13_53_35_pl.down

theorem scan11_13_53 : ScanOK case11_13_53 := ⟨boot11_13_53, fun z hz => by
  simp only [case11_13_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_13_53_2
  · exact gap11_13_53_5
  · exact gap11_13_53_6
  · exact gap11_13_53_7
  · exact gap11_13_53_8
  · exact gap11_13_53_18
  · exact gap11_13_53_19
  · exact gap11_13_53_29
  · exact gap11_13_53_32
  · exact gap11_13_53_35
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed11_13_17, scan11_13_17⟩, ⟨⟨seed11_13_19, scan11_13_19⟩, ⟨⟨seed11_13_23, scan11_13_23⟩, ⟨⟨seed11_13_29, scan11_13_29⟩, ⟨⟨seed11_13_31, scan11_13_31⟩, ⟨⟨seed11_13_37, scan11_13_37⟩, ⟨⟨seed11_13_41, scan11_13_41⟩, ⟨⟨seed11_13_43, scan11_13_43⟩, ⟨⟨seed11_13_47, scan11_13_47⟩, ⟨⟨seed11_13_53, scan11_13_53⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b q exp3 hn5b hn7b h11b h13b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b hn7b h11b h13b bound odd abundant primitive card)
