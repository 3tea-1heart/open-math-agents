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
  lower : 11 ≤ C.p ∧ 17 ≤ C.q ∧ 19 ≤ C.v
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q,C.v], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.v+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q,C.v], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (11 ≤ C.p ∧ 17 ≤ C.q ∧ 19 ≤ C.v) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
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
    · calc 36 * 3 ≤ 27 * 11 * 17 * 19 := by decide
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.p ≤ 27 * C.p * 17 * 19 := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.q ≤ 27 * 11 * C.q * 19 := by omega
        _ ≤ 27 * C.p * C.q * C.v := by gcongr
    · calc 36 * C.v ≤ 27 * 11 * 17 * C.v := by omega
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

def case11_17_19 : Case := ⟨11,17,19,[2, 5, 6, 7, 8, 16, 25, 35]⟩
def case11_17_23 : Case := ⟨11,17,23,[2, 5, 6, 7, 8, 16, 19, 22, 25]⟩
def case11_17_29 : Case := ⟨11,17,29,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35]⟩
def case11_17_31 : Case := ⟨11,17,31,[2, 5, 6, 7, 8, 16, 19, 22, 25]⟩
def case11_17_37 : Case := ⟨11,17,37,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35]⟩
def case11_17_41 : Case := ⟨11,17,41,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49, 76]⟩
def case11_17_43 : Case := ⟨11,17,43,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49]⟩
def case11_19_23 : Case := ⟨11,19,23,[2, 5, 6, 7, 8, 16, 17, 18, 25]⟩
def case11_19_29 : Case := ⟨11,19,29,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]⟩
def case11_19_31 : Case := ⟨11,19,31,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26]⟩
def case11_19_37 : Case := ⟨11,19,37,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]⟩
def case11_19_41 : Case := ⟨11,19,41,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]⟩
def case11_19_43 : Case := ⟨11,19,43,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]⟩
def case11_23_29 : Case := ⟨11,23,29,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 58]⟩
def case11_23_31 : Case := ⟨11,23,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49]⟩
def case11_23_37 : Case := ⟨11,23,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 55]⟩
def case11_23_41 : Case := ⟨11,23,41,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49, 58]⟩
def case11_29_31 : Case := ⟨11,29,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26]⟩
def case11_29_37 : Case := ⟨11,29,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 35, 55, 95]⟩
def case11_31_37 : Case := ⟨11,31,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 66, 86]⟩
def casesList := [case11_17_19, case11_17_23, case11_17_29, case11_17_31, case11_17_37, case11_17_41, case11_17_43, case11_19_23, case11_19_29, case11_19_31, case11_19_37, case11_19_41, case11_19_43, case11_23_29, case11_23_31, case11_23_37, case11_23_41, case11_29_31, case11_29_37, case11_31_37]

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
private def candidates3_pl : PLift (∀ q ∈ List.range 39, 17 ≤ q → q.Prime →
    ∀ v ∈ List.range 47, q+2 ≤ v → v.Prime →
    possibleTriple 11 q v (v+2) →
    ∃ C ∈ casesList, 11 = C.p ∧ q = C.q ∧ v = C.v) := ⟨by decide +kernel⟩

theorem candidates3 : ∀ q ∈ List.range 39, 17 ≤ q → q.Prime →
    ∀ v ∈ List.range 47, q+2 ≤ v → v.Prime →
    possibleTriple 11 q v (v+2) →
    ∃ C ∈ casesList, 11 = C.p ∧ q = C.q ∧ v = C.v := candidates3_pl.down

theorem chooseCase3 {p q v : ℕ} (hp_eq : p = 11) (ql : 17 ≤ q) (qp : q.Prime) (qv : q+2 ≤ v) (vp : v.Prime)
    (poss : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ v → d ≤ v+2 → possibleTriple a b c d) :
    ∃ C ∈ casesList, p = C.p ∧ q = C.q ∧ v = C.v := by
  subst hp_eq
  have qu : q < 39 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 11 39 41 43)
      (poss 11 39 41 43 (by decide) (by decide) (by decide) (by decide) le_rfl bad (by omega) (by omega))
  have vu : v < 47 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 11 17 47 49)
      (poss 11 17 47 49 (by decide) (by decide) (by decide) (by decide) le_rfl ql bad (by omega))
  exact candidates3 q (List.mem_range.mpr qu) ql qp v (List.mem_range.mpr vu) qv vp
    (poss 11 q v _ (by decide) (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl)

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
    have h : 95931 ≤ m := by
      dsimp only [m]
      calc 95931 = 27 * 11 * 17 * 19 := by decide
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
    have p2 : 40*11*17 ≤ 40*powerSum C.p i*powerSum C.q j := Nat.mul_le_mul p1 ((ql.trans (Nat.le_self_pow jp.ne' _)).trans (pow_le_sum _ _))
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
    (fit : TailFits 5 ((p,i)::(q,j)::(v,k)::(t,e)::xs)) (hp_eq : p = 11) (hq_ge : 17 ≤ q) (rep : LastSingle ((t,e)::xs)) :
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
  obtain ⟨C,mem,rfl,rfl,rfl⟩ := chooseCase3 hp_eq hq_ge qp qv vp poss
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
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (hn5b : ¬ 5 ∣ b) (hn7b : ¬ 7 ∣ b) (h11b : 11 ∣ b) (hn13b : ¬ 13 ∣ b)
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
  have hv_ge : 17 ≤ v := by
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
    have hvodd : Odd v := tail.2.2.2.2.2.2.2.2.1
    obtain ⟨kv, hkv⟩ := hvodd
    have : v ≠ 13 := fun h => hn13b (h ▸ hvb)
    have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
    clear h11b; omega
  exact select_case3 certificate aeq bound odd abundant primitive coords tail hp_eq hv_ge single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_19_pl : PLift (Seeded case11_17_19) := ⟨
  start (g:=35) (k:=135) (n:=25476) (last:=51)
    (L:=[1, 3, 9, 11, 17, 19, 27, 33, 51]) (D:=[57, 99, 153, 171, 187, 209, 297, 323, 459, 513, 561, 627, 969, 1683, 1881, 2907, 3553, 5049, 5643]) (by decide +kernel)⟩
theorem seed11_17_19 : Seeded case11_17_19 := seed11_17_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_19_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 95931 172800) 16 21 = true) := ⟨by decide +kernel⟩
theorem boot11_17_19_bo_8 : testOdd (bootStepPred 13365 48 7 95931 172800) 16 21 = true := boot11_17_19_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_19_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 95931 172800) 18 53 = true) := ⟨by decide +kernel⟩
theorem boot11_17_19_bo_9 : testOdd (bootStepPred 13365 48 7 95931 172800) 18 53 = true := boot11_17_19_bo_9_pl.down

theorem boot11_17_19_bc_10 : testOdd (bootStepPred 13365 48 7 95931 172800) 34 21 = true := testOdd_split_eq (by decide) (by decide) boot11_17_19_bo_8 boot11_17_19_bo_9

theorem boot11_17_19_b8_7 : bootstrap 13365 48 8 (case11_17_19.v+2) 95931 172800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot11_17_19_bc_10

theorem boot11_17_19_BL2h1_6 : (Nat.ble ((10^21-1)/case11_17_19.v+1) 95931 || (bootBody3 case11_17_19) 95931 172800) = true := or_right_true boot11_17_19_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_19_BL2h2_11_pl : PLift (powLoop case11_17_19.v ((10^21-1)/case11_17_19.v+1) (bootBody3 case11_17_19) 29 95931 172800 8640 = true) := ⟨by decide +kernel⟩
theorem boot11_17_19_BL2h2_11 : powLoop case11_17_19.v ((10^21-1)/case11_17_19.v+1) (bootBody3 case11_17_19) 29 95931 172800 8640 = true := boot11_17_19_BL2h2_11_pl.down

theorem boot11_17_19_BL2_5 : powLoop case11_17_19.v ((10^21-1)/case11_17_19.v+1) (bootBody3 case11_17_19) 30 5049 8640 8640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_17_19_BL2h1_6 boot11_17_19_BL2h2_11

theorem boot11_17_19_BL1h1_4 : (Nat.ble ((10^21-1)/case11_17_19.v+1) 5049 || (bootV3 case11_17_19) 5049 8640) = true := or_right_true boot11_17_19_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_19_BL1h2_12_pl : PLift (powLoop case11_17_19.q ((10^21-1)/case11_17_19.v+1) (bootV3 case11_17_19) 29 5049 8640 480 = true) := ⟨by decide +kernel⟩
theorem boot11_17_19_BL1h2_12 : powLoop case11_17_19.q ((10^21-1)/case11_17_19.v+1) (bootV3 case11_17_19) 29 5049 8640 480 = true := boot11_17_19_BL1h2_12_pl.down

theorem boot11_17_19_BL1_3 : powLoop case11_17_19.q ((10^21-1)/case11_17_19.v+1) (bootV3 case11_17_19) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_17_19_BL1h1_4 boot11_17_19_BL1h2_12

theorem boot11_17_19_BL0h1_2 : (Nat.ble ((10^21-1)/case11_17_19.v+1) 297 || (bootQ3 case11_17_19) 297 480) = true := or_right_true boot11_17_19_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_19_BL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/case11_17_19.v+1) 3267 || (bootQ3 case11_17_19) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem boot11_17_19_BL0h1_14 : (Nat.ble ((10^21-1)/case11_17_19.v+1) 3267 || (bootQ3 case11_17_19) 3267 5320) = true := boot11_17_19_BL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_19_BL0h2_15_pl : PLift (powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (bootQ3 case11_17_19) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem boot11_17_19_BL0h2_15 : powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (bootQ3 case11_17_19) 28 3267 5320 40 = true := boot11_17_19_BL0h2_15_pl.down

theorem boot11_17_19_BL0h2_13 : powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (bootQ3 case11_17_19) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_17_19_BL0h1_14 boot11_17_19_BL0h2_15

theorem boot11_17_19_btop_1 : powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (bootQ3 case11_17_19) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_17_19_BL0h1_2 boot11_17_19_BL0h2_13

theorem boot11_17_19 : scanBoot case11_17_19 = true := boot11_17_19_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_2_pl : PLift (scanGap case11_17_19 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_2 : scanGap case11_17_19 2 = true := gap11_17_19_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_5_pl : PLift (scanGap case11_17_19 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_5 : scanGap case11_17_19 5 = true := gap11_17_19_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_17_19.v+1) 297 || (gapQ3 case11_17_19 6) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_6_GL0h1_2 : (Nat.ble ((10^21-1)/case11_17_19.v+1) 297 || (gapQ3 case11_17_19 6) 297 480) = true := gap11_17_19_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_6_GL0h2_3_pl : PLift (powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (gapQ3 case11_17_19 6) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_6_GL0h2_3 : powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (gapQ3 case11_17_19 6) 29 297 480 40 = true := gap11_17_19_6_GL0h2_3_pl.down

theorem gap11_17_19_6_gtop_1 : powLoop case11_17_19.p ((10^21-1)/case11_17_19.v+1) (gapQ3 case11_17_19 6) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_17_19_6_GL0h1_2 gap11_17_19_6_GL0h2_3

theorem gap11_17_19_6 : scanGap case11_17_19 6 = true := gap11_17_19_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_7_pl : PLift (scanGap case11_17_19 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_7 : scanGap case11_17_19 7 = true := gap11_17_19_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_8_pl : PLift (scanGap case11_17_19 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_8 : scanGap case11_17_19 8 = true := gap11_17_19_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_16_pl : PLift (scanGap case11_17_19 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_16 : scanGap case11_17_19 16 = true := gap11_17_19_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_25_pl : PLift (scanGap case11_17_19 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_25 : scanGap case11_17_19 25 = true := gap11_17_19_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_19_35_pl : PLift (scanGap case11_17_19 35 = true) := ⟨by decide +kernel⟩
theorem gap11_17_19_35 : scanGap case11_17_19 35 = true := gap11_17_19_35_pl.down

theorem scan11_17_19 : ScanOK case11_17_19 := ⟨boot11_17_19, fun z hz => by
  simp only [case11_17_19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_19_2
  · exact gap11_17_19_5
  · exact gap11_17_19_6
  · exact gap11_17_19_7
  · exact gap11_17_19_8
  · exact gap11_17_19_16
  · exact gap11_17_19_25
  · exact gap11_17_19_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_23_pl : PLift (Seeded case11_17_23) := ⟨
  start (g:=25) (k:=65) (n:=29038) (last:=27)
    (L:=[1, 3, 9, 11, 17, 23, 27]) (D:=[33, 51, 69, 99, 153, 187, 207, 253, 297, 391, 459, 561, 621, 759, 1173, 1683, 2277, 3519, 4301, 5049, 6831]) (by decide +kernel)⟩
theorem seed11_17_23 : Seeded case11_17_23 := seed11_17_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_23_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_17_23.v+1) 297 || (bootQ3 case11_17_23) 297 480) = true) := ⟨by decide +kernel⟩
theorem boot11_17_23_BL0h1_2 : (Nat.ble ((10^21-1)/case11_17_23.v+1) 297 || (bootQ3 case11_17_23) 297 480) = true := boot11_17_23_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_23_BL0h2_3_pl : PLift (powLoop case11_17_23.p ((10^21-1)/case11_17_23.v+1) (bootQ3 case11_17_23) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem boot11_17_23_BL0h2_3 : powLoop case11_17_23.p ((10^21-1)/case11_17_23.v+1) (bootQ3 case11_17_23) 29 297 480 40 = true := boot11_17_23_BL0h2_3_pl.down

theorem boot11_17_23_btop_1 : powLoop case11_17_23.p ((10^21-1)/case11_17_23.v+1) (bootQ3 case11_17_23) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_17_23_BL0h1_2 boot11_17_23_BL0h2_3

theorem boot11_17_23 : scanBoot case11_17_23 = true := boot11_17_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_2_pl : PLift (scanGap case11_17_23 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_2 : scanGap case11_17_23 2 = true := gap11_17_23_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_5_pl : PLift (scanGap case11_17_23 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_5 : scanGap case11_17_23 5 = true := gap11_17_23_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_6_pl : PLift (scanGap case11_17_23 6 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_6 : scanGap case11_17_23 6 = true := gap11_17_23_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_7_pl : PLift (scanGap case11_17_23 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_7 : scanGap case11_17_23 7 = true := gap11_17_23_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_8_pl : PLift (scanGap case11_17_23 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_8 : scanGap case11_17_23 8 = true := gap11_17_23_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_16_pl : PLift (scanGap case11_17_23 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_16 : scanGap case11_17_23 16 = true := gap11_17_23_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_19_pl : PLift (scanGap case11_17_23 19 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_19 : scanGap case11_17_23 19 = true := gap11_17_23_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_22_pl : PLift (scanGap case11_17_23 22 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_22 : scanGap case11_17_23 22 = true := gap11_17_23_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_23_25_pl : PLift (scanGap case11_17_23 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_23_25 : scanGap case11_17_23 25 = true := gap11_17_23_25_pl.down

theorem scan11_17_23 : ScanOK case11_17_23 := ⟨boot11_17_23, fun z hz => by
  simp only [case11_17_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_23_2
  · exact gap11_17_23_5
  · exact gap11_17_23_6
  · exact gap11_17_23_7
  · exact gap11_17_23_8
  · exact gap11_17_23_16
  · exact gap11_17_23_19
  · exact gap11_17_23_22
  · exact gap11_17_23_25
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_29_pl : PLift (Seeded case11_17_29) := ⟨
  start (g:=35) (k:=94) (n:=47667) (last:=33)
    (L:=[1, 3, 9, 11, 17, 27, 29, 33]) (D:=[51, 87, 99, 153, 187, 261, 297, 319, 459, 493, 561, 783, 957, 1479, 1683, 2871, 4437, 5049, 5423, 8613, 13311]) (by decide +kernel)⟩
theorem seed11_17_29 : Seeded case11_17_29 := seed11_17_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_29_pl : PLift (scanBoot case11_17_29 = true) := ⟨by decide +kernel⟩
theorem boot11_17_29 : scanBoot case11_17_29 = true := boot11_17_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_2_pl : PLift (scanGap case11_17_29 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_2 : scanGap case11_17_29 2 = true := gap11_17_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_5_pl : PLift (scanGap case11_17_29 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_5 : scanGap case11_17_29 5 = true := gap11_17_29_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_6_pl : PLift (scanGap case11_17_29 6 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_6 : scanGap case11_17_29 6 = true := gap11_17_29_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_7_pl : PLift (scanGap case11_17_29 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_7 : scanGap case11_17_29 7 = true := gap11_17_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_8_pl : PLift (scanGap case11_17_29 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_8 : scanGap case11_17_29 8 = true := gap11_17_29_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_16_pl : PLift (scanGap case11_17_29 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_16 : scanGap case11_17_29 16 = true := gap11_17_29_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_19_pl : PLift (scanGap case11_17_29 19 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_19 : scanGap case11_17_29 19 = true := gap11_17_29_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_22_pl : PLift (scanGap case11_17_29 22 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_22 : scanGap case11_17_29 22 = true := gap11_17_29_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_25_pl : PLift (scanGap case11_17_29 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_25 : scanGap case11_17_29 25 = true := gap11_17_29_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_29_35_pl : PLift (scanGap case11_17_29 35 = true) := ⟨by decide +kernel⟩
theorem gap11_17_29_35 : scanGap case11_17_29 35 = true := gap11_17_29_35_pl.down

theorem scan11_17_29 : ScanOK case11_17_29 := ⟨boot11_17_29, fun z hz => by
  simp only [case11_17_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_29_2
  · exact gap11_17_29_5
  · exact gap11_17_29_6
  · exact gap11_17_29_7
  · exact gap11_17_29_8
  · exact gap11_17_29_16
  · exact gap11_17_29_19
  · exact gap11_17_29_22
  · exact gap11_17_29_25
  · exact gap11_17_29_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_31_pl : PLift (Seeded case11_17_31) := ⟨
  start (g:=25) (k:=157) (n:=50371) (last:=51)
    (L:=[1, 3, 9, 11, 17, 27, 31, 33, 51]) (D:=[93, 99, 153, 187, 279, 297, 341, 459, 527, 561, 837, 1023, 1581, 1683, 3069, 4743, 5049, 5797, 9207, 14229]) (by decide +kernel)⟩
theorem seed11_17_31 : Seeded case11_17_31 := seed11_17_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_31_pl : PLift (scanBoot case11_17_31 = true) := ⟨by decide +kernel⟩
theorem boot11_17_31 : scanBoot case11_17_31 = true := boot11_17_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_2_pl : PLift (scanGap case11_17_31 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_2 : scanGap case11_17_31 2 = true := gap11_17_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_5_pl : PLift (scanGap case11_17_31 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_5 : scanGap case11_17_31 5 = true := gap11_17_31_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_6_pl : PLift (scanGap case11_17_31 6 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_6 : scanGap case11_17_31 6 = true := gap11_17_31_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_7_pl : PLift (scanGap case11_17_31 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_7 : scanGap case11_17_31 7 = true := gap11_17_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_8_pl : PLift (scanGap case11_17_31 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_8 : scanGap case11_17_31 8 = true := gap11_17_31_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_16_pl : PLift (scanGap case11_17_31 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_16 : scanGap case11_17_31 16 = true := gap11_17_31_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_19_pl : PLift (scanGap case11_17_31 19 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_19 : scanGap case11_17_31 19 = true := gap11_17_31_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_22_pl : PLift (scanGap case11_17_31 22 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_22 : scanGap case11_17_31 22 = true := gap11_17_31_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_31_25_pl : PLift (scanGap case11_17_31 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_31_25 : scanGap case11_17_31 25 = true := gap11_17_31_25_pl.down

theorem scan11_17_31 : ScanOK case11_17_31 := ⟨boot11_17_31, fun z hz => by
  simp only [case11_17_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_31_2
  · exact gap11_17_31_5
  · exact gap11_17_31_6
  · exact gap11_17_31_7
  · exact gap11_17_31_8
  · exact gap11_17_31_16
  · exact gap11_17_31_19
  · exact gap11_17_31_22
  · exact gap11_17_31_25
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_37_pl : PLift (Seeded case11_17_37) := ⟨
  start (g:=35) (k:=102) (n:=58443) (last:=37)
    (L:=[1, 3, 9, 11, 17, 27, 33, 37]) (D:=[51, 99, 111, 153, 187, 297, 333, 407, 459, 561, 629, 999, 1221, 1683, 1887, 3663, 5049, 5661, 6919, 10989, 16983]) (by decide +kernel)⟩
theorem seed11_17_37 : Seeded case11_17_37 := seed11_17_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_37_pl : PLift (scanBoot case11_17_37 = true) := ⟨by decide +kernel⟩
theorem boot11_17_37 : scanBoot case11_17_37 = true := boot11_17_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_2_pl : PLift (scanGap case11_17_37 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_2 : scanGap case11_17_37 2 = true := gap11_17_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_5_pl : PLift (scanGap case11_17_37 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_5 : scanGap case11_17_37 5 = true := gap11_17_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_6_pl : PLift (scanGap case11_17_37 6 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_6 : scanGap case11_17_37 6 = true := gap11_17_37_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_7_pl : PLift (scanGap case11_17_37 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_7 : scanGap case11_17_37 7 = true := gap11_17_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_8_pl : PLift (scanGap case11_17_37 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_8 : scanGap case11_17_37 8 = true := gap11_17_37_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_16_pl : PLift (scanGap case11_17_37 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_16 : scanGap case11_17_37 16 = true := gap11_17_37_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_19_pl : PLift (scanGap case11_17_37 19 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_19 : scanGap case11_17_37 19 = true := gap11_17_37_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_22_pl : PLift (scanGap case11_17_37 22 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_22 : scanGap case11_17_37 22 = true := gap11_17_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_25_pl : PLift (scanGap case11_17_37 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_25 : scanGap case11_17_37 25 = true := gap11_17_37_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_37_35_pl : PLift (scanGap case11_17_37 35 = true) := ⟨by decide +kernel⟩
theorem gap11_17_37_35 : scanGap case11_17_37 35 = true := gap11_17_37_35_pl.down

theorem scan11_17_37 : ScanOK case11_17_37 := ⟨boot11_17_37, fun z hz => by
  simp only [case11_17_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_37_2
  · exact gap11_17_37_5
  · exact gap11_17_37_6
  · exact gap11_17_37_7
  · exact gap11_17_37_8
  · exact gap11_17_37_16
  · exact gap11_17_37_19
  · exact gap11_17_37_22
  · exact gap11_17_37_25
  · exact gap11_17_37_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_41_pl : PLift (Seeded case11_17_41) := ⟨
  start (g:=76) (k:=215) (n:=63790) (last:=99)
    (L:=[1, 3, 9, 11, 17, 27, 33, 41, 51, 99]) (D:=[123, 153, 187, 297, 369, 451, 459, 561, 697, 1107, 1353, 1683, 2091, 4059, 5049, 6273, 7667, 12177, 18819]) (by decide +kernel)⟩
theorem seed11_17_41 : Seeded case11_17_41 := seed11_17_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_41_pl : PLift (scanBoot case11_17_41 = true) := ⟨by decide +kernel⟩
theorem boot11_17_41 : scanBoot case11_17_41 = true := boot11_17_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_2_pl : PLift (scanGap case11_17_41 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_2 : scanGap case11_17_41 2 = true := gap11_17_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_5_pl : PLift (scanGap case11_17_41 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_5 : scanGap case11_17_41 5 = true := gap11_17_41_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_6_pl : PLift (scanGap case11_17_41 6 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_6 : scanGap case11_17_41 6 = true := gap11_17_41_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_7_pl : PLift (scanGap case11_17_41 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_7 : scanGap case11_17_41 7 = true := gap11_17_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_8_pl : PLift (scanGap case11_17_41 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_8 : scanGap case11_17_41 8 = true := gap11_17_41_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_16_pl : PLift (scanGap case11_17_41 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_16 : scanGap case11_17_41 16 = true := gap11_17_41_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_19_pl : PLift (scanGap case11_17_41 19 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_19 : scanGap case11_17_41 19 = true := gap11_17_41_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_22_pl : PLift (scanGap case11_17_41 22 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_22 : scanGap case11_17_41 22 = true := gap11_17_41_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_25_pl : PLift (scanGap case11_17_41 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_25 : scanGap case11_17_41 25 = true := gap11_17_41_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_35_pl : PLift (scanGap case11_17_41 35 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_35 : scanGap case11_17_41 35 = true := gap11_17_41_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_49_pl : PLift (scanGap case11_17_41 49 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_49 : scanGap case11_17_41 49 = true := gap11_17_41_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_41_76_pl : PLift (scanGap case11_17_41 76 = true) := ⟨by decide +kernel⟩
theorem gap11_17_41_76 : scanGap case11_17_41 76 = true := gap11_17_41_76_pl.down

theorem scan11_17_41 : ScanOK case11_17_41 := ⟨boot11_17_41, fun z hz => by
  simp only [case11_17_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_41_2
  · exact gap11_17_41_5
  · exact gap11_17_41_6
  · exact gap11_17_41_7
  · exact gap11_17_41_8
  · exact gap11_17_41_16
  · exact gap11_17_41_19
  · exact gap11_17_41_22
  · exact gap11_17_41_25
  · exact gap11_17_41_35
  · exact gap11_17_41_49
  · exact gap11_17_41_76
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_17_43_pl : PLift (Seeded case11_17_43) := ⟨
  start (g:=49) (k:=244) (n:=66511) (last:=99)
    (L:=[1, 3, 9, 11, 17, 27, 33, 43, 51, 99]) (D:=[129, 153, 187, 297, 387, 459, 473, 561, 731, 1161, 1419, 1683, 2193, 4257, 5049, 6579, 8041, 12771, 19737]) (by decide +kernel)⟩
theorem seed11_17_43 : Seeded case11_17_43 := seed11_17_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_17_43_pl : PLift (scanBoot case11_17_43 = true) := ⟨by decide +kernel⟩
theorem boot11_17_43 : scanBoot case11_17_43 = true := boot11_17_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_2_pl : PLift (scanGap case11_17_43 2 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_2 : scanGap case11_17_43 2 = true := gap11_17_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_5_pl : PLift (scanGap case11_17_43 5 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_5 : scanGap case11_17_43 5 = true := gap11_17_43_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_6_pl : PLift (scanGap case11_17_43 6 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_6 : scanGap case11_17_43 6 = true := gap11_17_43_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_7_pl : PLift (scanGap case11_17_43 7 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_7 : scanGap case11_17_43 7 = true := gap11_17_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_8_pl : PLift (scanGap case11_17_43 8 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_8 : scanGap case11_17_43 8 = true := gap11_17_43_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_16_pl : PLift (scanGap case11_17_43 16 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_16 : scanGap case11_17_43 16 = true := gap11_17_43_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_19_pl : PLift (scanGap case11_17_43 19 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_19 : scanGap case11_17_43 19 = true := gap11_17_43_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_22_pl : PLift (scanGap case11_17_43 22 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_22 : scanGap case11_17_43 22 = true := gap11_17_43_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_25_pl : PLift (scanGap case11_17_43 25 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_25 : scanGap case11_17_43 25 = true := gap11_17_43_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_35_pl : PLift (scanGap case11_17_43 35 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_35 : scanGap case11_17_43 35 = true := gap11_17_43_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_17_43_49_pl : PLift (scanGap case11_17_43 49 = true) := ⟨by decide +kernel⟩
theorem gap11_17_43_49 : scanGap case11_17_43 49 = true := gap11_17_43_49_pl.down

theorem scan11_17_43 : ScanOK case11_17_43 := ⟨boot11_17_43, fun z hz => by
  simp only [case11_17_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_17_43_2
  · exact gap11_17_43_5
  · exact gap11_17_43_6
  · exact gap11_17_43_7
  · exact gap11_17_43_8
  · exact gap11_17_43_16
  · exact gap11_17_43_19
  · exact gap11_17_43_22
  · exact gap11_17_43_25
  · exact gap11_17_43_35
  · exact gap11_17_43_49
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_19_23_pl : PLift (Seeded case11_19_23) := ⟨
  start (g:=25) (k:=67) (n:=42901) (last:=27)
    (L:=[1, 3, 9, 11, 19, 23, 27]) (D:=[33, 57, 69, 99, 171, 207, 209, 253, 297, 437, 513, 621, 627, 759, 1311, 1881, 2277, 3933, 4807, 5643, 6831, 11799]) (by decide +kernel)⟩
theorem seed11_19_23 : Seeded case11_19_23 := seed11_19_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_23_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_19_23.v+1) 297 || (bootQ3 case11_19_23) 297 480) = true) := ⟨by decide +kernel⟩
theorem boot11_19_23_BL0h1_2 : (Nat.ble ((10^21-1)/case11_19_23.v+1) 297 || (bootQ3 case11_19_23) 297 480) = true := boot11_19_23_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_23_BL0h2_3_pl : PLift (powLoop case11_19_23.p ((10^21-1)/case11_19_23.v+1) (bootQ3 case11_19_23) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem boot11_19_23_BL0h2_3 : powLoop case11_19_23.p ((10^21-1)/case11_19_23.v+1) (bootQ3 case11_19_23) 29 297 480 40 = true := boot11_19_23_BL0h2_3_pl.down

theorem boot11_19_23_btop_1 : powLoop case11_19_23.p ((10^21-1)/case11_19_23.v+1) (bootQ3 case11_19_23) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot11_19_23_BL0h1_2 boot11_19_23_BL0h2_3

theorem boot11_19_23 : scanBoot case11_19_23 = true := boot11_19_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_2_pl : PLift (scanGap case11_19_23 2 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_2 : scanGap case11_19_23 2 = true := gap11_19_23_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_5_pl : PLift (scanGap case11_19_23 5 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_5 : scanGap case11_19_23 5 = true := gap11_19_23_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_6_pl : PLift (scanGap case11_19_23 6 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_6 : scanGap case11_19_23 6 = true := gap11_19_23_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_7_pl : PLift (scanGap case11_19_23 7 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_7 : scanGap case11_19_23 7 = true := gap11_19_23_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_8_pl : PLift (scanGap case11_19_23 8 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_8 : scanGap case11_19_23 8 = true := gap11_19_23_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_16_pl : PLift (scanGap case11_19_23 16 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_16 : scanGap case11_19_23 16 = true := gap11_19_23_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_17_pl : PLift (scanGap case11_19_23 17 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_17 : scanGap case11_19_23 17 = true := gap11_19_23_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_18_GL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case11_19_23.v+1) 129789 || (gapBody3 case11_19_23 18) 129789 230400) = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_18_GL2h1_6 : (Nat.ble ((10^21-1)/case11_19_23.v+1) 129789 || (gapBody3 case11_19_23 18) 129789 230400) = true := gap11_19_23_18_GL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_18_GL2h2_7_pl : PLift (powLoop case11_19_23.v ((10^21-1)/case11_19_23.v+1) (gapBody3 case11_19_23 18) 29 129789 230400 9600 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_18_GL2h2_7 : powLoop case11_19_23.v ((10^21-1)/case11_19_23.v+1) (gapBody3 case11_19_23 18) 29 129789 230400 9600 = true := gap11_19_23_18_GL2h2_7_pl.down

theorem gap11_19_23_18_GL2_5 : powLoop case11_19_23.v ((10^21-1)/case11_19_23.v+1) (gapBody3 case11_19_23 18) 30 5643 9600 9600 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_19_23_18_GL2h1_6 gap11_19_23_18_GL2h2_7

theorem gap11_19_23_18_GL1h1_4 : (Nat.ble ((10^21-1)/case11_19_23.v+1) 5643 || (gapV3 case11_19_23 18) 5643 9600) = true := or_right_true gap11_19_23_18_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_18_GL1h2_8_pl : PLift (powLoop case11_19_23.q ((10^21-1)/case11_19_23.v+1) (gapV3 case11_19_23 18) 29 5643 9600 480 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_18_GL1h2_8 : powLoop case11_19_23.q ((10^21-1)/case11_19_23.v+1) (gapV3 case11_19_23 18) 29 5643 9600 480 = true := gap11_19_23_18_GL1h2_8_pl.down

theorem gap11_19_23_18_GL1_3 : powLoop case11_19_23.q ((10^21-1)/case11_19_23.v+1) (gapV3 case11_19_23 18) 30 297 480 480 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_19_23_18_GL1h1_4 gap11_19_23_18_GL1h2_8

theorem gap11_19_23_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_19_23.v+1) 297 || (gapQ3 case11_19_23 18) 297 480) = true := or_right_true gap11_19_23_18_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_18_GL0h2_9_pl : PLift (powLoop case11_19_23.p ((10^21-1)/case11_19_23.v+1) (gapQ3 case11_19_23 18) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_18_GL0h2_9 : powLoop case11_19_23.p ((10^21-1)/case11_19_23.v+1) (gapQ3 case11_19_23 18) 29 297 480 40 = true := gap11_19_23_18_GL0h2_9_pl.down

theorem gap11_19_23_18_gtop_1 : powLoop case11_19_23.p ((10^21-1)/case11_19_23.v+1) (gapQ3 case11_19_23 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_19_23_18_GL0h1_2 gap11_19_23_18_GL0h2_9

theorem gap11_19_23_18 : scanGap case11_19_23 18 = true := gap11_19_23_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_23_25_pl : PLift (scanGap case11_19_23 25 = true) := ⟨by decide +kernel⟩
theorem gap11_19_23_25 : scanGap case11_19_23 25 = true := gap11_19_23_25_pl.down

theorem scan11_19_23 : ScanOK case11_19_23 := ⟨boot11_19_23, fun z hz => by
  simp only [case11_19_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_19_23_2
  · exact gap11_19_23_5
  · exact gap11_19_23_6
  · exact gap11_19_23_7
  · exact gap11_19_23_8
  · exact gap11_19_23_16
  · exact gap11_19_23_17
  · exact gap11_19_23_18
  · exact gap11_19_23_25
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_19_29_pl : PLift (Seeded case11_19_29) := ⟨
  start (g:=35) (k:=96) (n:=51585) (last:=33)
    (L:=[1, 3, 9, 11, 19, 27, 29, 33]) (D:=[57, 87, 99, 171, 209, 261, 297, 319, 513, 551, 627, 783, 957, 1653, 1881, 2871, 4959, 5643, 6061, 8613, 14877]) (by decide +kernel)⟩
theorem seed11_19_29 : Seeded case11_19_29 := seed11_19_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_29_pl : PLift (scanBoot case11_19_29 = true) := ⟨by decide +kernel⟩
theorem boot11_19_29 : scanBoot case11_19_29 = true := boot11_19_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_2_pl : PLift (scanGap case11_19_29 2 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_2 : scanGap case11_19_29 2 = true := gap11_19_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_5_pl : PLift (scanGap case11_19_29 5 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_5 : scanGap case11_19_29 5 = true := gap11_19_29_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_6_pl : PLift (scanGap case11_19_29 6 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_6 : scanGap case11_19_29 6 = true := gap11_19_29_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_7_pl : PLift (scanGap case11_19_29 7 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_7 : scanGap case11_19_29 7 = true := gap11_19_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_8_pl : PLift (scanGap case11_19_29 8 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_8 : scanGap case11_19_29 8 = true := gap11_19_29_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_16_pl : PLift (scanGap case11_19_29 16 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_16 : scanGap case11_19_29 16 = true := gap11_19_29_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_17_pl : PLift (scanGap case11_19_29 17 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_17 : scanGap case11_19_29 17 = true := gap11_19_29_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_19_29.v+1) 297 || (gapQ3 case11_19_29 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_19_29.v+1) 297 || (gapQ3 case11_19_29 18) 297 480) = true := gap11_19_29_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_18_GL0h2_3_pl : PLift (powLoop case11_19_29.p ((10^21-1)/case11_19_29.v+1) (gapQ3 case11_19_29 18) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_18_GL0h2_3 : powLoop case11_19_29.p ((10^21-1)/case11_19_29.v+1) (gapQ3 case11_19_29 18) 29 297 480 40 = true := gap11_19_29_18_GL0h2_3_pl.down

theorem gap11_19_29_18_gtop_1 : powLoop case11_19_29.p ((10^21-1)/case11_19_29.v+1) (gapQ3 case11_19_29 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_19_29_18_GL0h1_2 gap11_19_29_18_GL0h2_3

theorem gap11_19_29_18 : scanGap case11_19_29 18 = true := gap11_19_29_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_25_pl : PLift (scanGap case11_19_29 25 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_25 : scanGap case11_19_29 25 = true := gap11_19_29_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_26_pl : PLift (scanGap case11_19_29 26 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_26 : scanGap case11_19_29 26 = true := gap11_19_29_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_29_35_pl : PLift (scanGap case11_19_29 35 = true) := ⟨by decide +kernel⟩
theorem gap11_19_29_35 : scanGap case11_19_29 35 = true := gap11_19_29_35_pl.down

theorem scan11_19_29 : ScanOK case11_19_29 := ⟨boot11_19_29, fun z hz => by
  simp only [case11_19_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_19_29_2
  · exact gap11_19_29_5
  · exact gap11_19_29_6
  · exact gap11_19_29_7
  · exact gap11_19_29_8
  · exact gap11_19_29_16
  · exact gap11_19_29_17
  · exact gap11_19_29_18
  · exact gap11_19_29_25
  · exact gap11_19_29_26
  · exact gap11_19_29_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_19_31_pl : PLift (Seeded case11_19_31) := ⟨
  start (g:=26) (k:=74) (n:=54492) (last:=31)
    (L:=[1, 3, 9, 11, 19, 27, 31]) (D:=[33, 57, 93, 99, 171, 209, 279, 297, 341, 513, 589, 627, 837, 1023, 1767, 1881, 3069, 5301, 5643, 6479, 9207, 15903]) (by decide +kernel)⟩
theorem seed11_19_31 : Seeded case11_19_31 := seed11_19_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_31_pl : PLift (scanBoot case11_19_31 = true) := ⟨by decide +kernel⟩
theorem boot11_19_31 : scanBoot case11_19_31 = true := boot11_19_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_2_pl : PLift (scanGap case11_19_31 2 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_2 : scanGap case11_19_31 2 = true := gap11_19_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_5_pl : PLift (scanGap case11_19_31 5 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_5 : scanGap case11_19_31 5 = true := gap11_19_31_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_6_pl : PLift (scanGap case11_19_31 6 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_6 : scanGap case11_19_31 6 = true := gap11_19_31_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_7_pl : PLift (scanGap case11_19_31 7 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_7 : scanGap case11_19_31 7 = true := gap11_19_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_8_pl : PLift (scanGap case11_19_31 8 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_8 : scanGap case11_19_31 8 = true := gap11_19_31_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_16_pl : PLift (scanGap case11_19_31 16 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_16 : scanGap case11_19_31 16 = true := gap11_19_31_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_17_pl : PLift (scanGap case11_19_31 17 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_17 : scanGap case11_19_31 17 = true := gap11_19_31_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_19_31.v+1) 297 || (gapQ3 case11_19_31 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_19_31.v+1) 297 || (gapQ3 case11_19_31 18) 297 480) = true := gap11_19_31_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_18_GL0h2_3_pl : PLift (powLoop case11_19_31.p ((10^21-1)/case11_19_31.v+1) (gapQ3 case11_19_31 18) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_18_GL0h2_3 : powLoop case11_19_31.p ((10^21-1)/case11_19_31.v+1) (gapQ3 case11_19_31 18) 29 297 480 40 = true := gap11_19_31_18_GL0h2_3_pl.down

theorem gap11_19_31_18_gtop_1 : powLoop case11_19_31.p ((10^21-1)/case11_19_31.v+1) (gapQ3 case11_19_31 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_19_31_18_GL0h1_2 gap11_19_31_18_GL0h2_3

theorem gap11_19_31_18 : scanGap case11_19_31 18 = true := gap11_19_31_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_25_pl : PLift (scanGap case11_19_31 25 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_25 : scanGap case11_19_31 25 = true := gap11_19_31_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_31_26_pl : PLift (scanGap case11_19_31 26 = true) := ⟨by decide +kernel⟩
theorem gap11_19_31_26 : scanGap case11_19_31 26 = true := gap11_19_31_26_pl.down

theorem scan11_19_31 : ScanOK case11_19_31 := ⟨boot11_19_31, fun z hz => by
  simp only [case11_19_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_19_31_2
  · exact gap11_19_31_5
  · exact gap11_19_31_6
  · exact gap11_19_31_7
  · exact gap11_19_31_8
  · exact gap11_19_31_16
  · exact gap11_19_31_17
  · exact gap11_19_31_18
  · exact gap11_19_31_25
  · exact gap11_19_31_26
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_19_37_pl : PLift (Seeded case11_19_37) := ⟨
  start (g:=35) (k:=104) (n:=63177) (last:=37)
    (L:=[1, 3, 9, 11, 19, 27, 33, 37]) (D:=[57, 99, 111, 171, 209, 297, 333, 407, 513, 627, 703, 999, 1221, 1881, 2109, 3663, 5643, 6327, 7733, 10989, 18981]) (by decide +kernel)⟩
theorem seed11_19_37 : Seeded case11_19_37 := seed11_19_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_37_pl : PLift (scanBoot case11_19_37 = true) := ⟨by decide +kernel⟩
theorem boot11_19_37 : scanBoot case11_19_37 = true := boot11_19_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_2_pl : PLift (scanGap case11_19_37 2 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_2 : scanGap case11_19_37 2 = true := gap11_19_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_5_pl : PLift (scanGap case11_19_37 5 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_5 : scanGap case11_19_37 5 = true := gap11_19_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_6_pl : PLift (scanGap case11_19_37 6 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_6 : scanGap case11_19_37 6 = true := gap11_19_37_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_7_pl : PLift (scanGap case11_19_37 7 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_7 : scanGap case11_19_37 7 = true := gap11_19_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_8_pl : PLift (scanGap case11_19_37 8 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_8 : scanGap case11_19_37 8 = true := gap11_19_37_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_16_pl : PLift (scanGap case11_19_37 16 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_16 : scanGap case11_19_37 16 = true := gap11_19_37_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_17_pl : PLift (scanGap case11_19_37 17 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_17 : scanGap case11_19_37 17 = true := gap11_19_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_18_pl : PLift (scanGap case11_19_37 18 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_18 : scanGap case11_19_37 18 = true := gap11_19_37_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_25_pl : PLift (scanGap case11_19_37 25 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_25 : scanGap case11_19_37 25 = true := gap11_19_37_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_26_pl : PLift (scanGap case11_19_37 26 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_26 : scanGap case11_19_37 26 = true := gap11_19_37_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_37_35_pl : PLift (scanGap case11_19_37 35 = true) := ⟨by decide +kernel⟩
theorem gap11_19_37_35 : scanGap case11_19_37 35 = true := gap11_19_37_35_pl.down

theorem scan11_19_37 : ScanOK case11_19_37 := ⟨boot11_19_37, fun z hz => by
  simp only [case11_19_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_19_37_2
  · exact gap11_19_37_5
  · exact gap11_19_37_6
  · exact gap11_19_37_7
  · exact gap11_19_37_8
  · exact gap11_19_37_16
  · exact gap11_19_37_17
  · exact gap11_19_37_18
  · exact gap11_19_37_25
  · exact gap11_19_37_26
  · exact gap11_19_37_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_19_41_pl : PLift (Seeded case11_19_41) := ⟨
  start (g:=35) (k:=108) (n:=68973) (last:=41)
    (L:=[1, 3, 9, 11, 19, 27, 33, 41]) (D:=[57, 99, 123, 171, 209, 297, 369, 451, 513, 627, 779, 1107, 1353, 1881, 2337, 4059, 5643, 7011, 8569, 12177, 21033]) (by decide +kernel)⟩
theorem seed11_19_41 : Seeded case11_19_41 := seed11_19_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_41_pl : PLift (scanBoot case11_19_41 = true) := ⟨by decide +kernel⟩
theorem boot11_19_41 : scanBoot case11_19_41 = true := boot11_19_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_2_pl : PLift (scanGap case11_19_41 2 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_2 : scanGap case11_19_41 2 = true := gap11_19_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_5_pl : PLift (scanGap case11_19_41 5 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_5 : scanGap case11_19_41 5 = true := gap11_19_41_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_6_pl : PLift (scanGap case11_19_41 6 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_6 : scanGap case11_19_41 6 = true := gap11_19_41_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_7_pl : PLift (scanGap case11_19_41 7 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_7 : scanGap case11_19_41 7 = true := gap11_19_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_8_pl : PLift (scanGap case11_19_41 8 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_8 : scanGap case11_19_41 8 = true := gap11_19_41_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_16_pl : PLift (scanGap case11_19_41 16 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_16 : scanGap case11_19_41 16 = true := gap11_19_41_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_17_pl : PLift (scanGap case11_19_41 17 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_17 : scanGap case11_19_41 17 = true := gap11_19_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_18_pl : PLift (scanGap case11_19_41 18 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_18 : scanGap case11_19_41 18 = true := gap11_19_41_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_25_pl : PLift (scanGap case11_19_41 25 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_25 : scanGap case11_19_41 25 = true := gap11_19_41_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_26_pl : PLift (scanGap case11_19_41 26 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_26 : scanGap case11_19_41 26 = true := gap11_19_41_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_41_35_pl : PLift (scanGap case11_19_41 35 = true) := ⟨by decide +kernel⟩
theorem gap11_19_41_35 : scanGap case11_19_41 35 = true := gap11_19_41_35_pl.down

theorem scan11_19_41 : ScanOK case11_19_41 := ⟨boot11_19_41, fun z hz => by
  simp only [case11_19_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_19_41_2
  · exact gap11_19_41_5
  · exact gap11_19_41_6
  · exact gap11_19_41_7
  · exact gap11_19_41_8
  · exact gap11_19_41_16
  · exact gap11_19_41_17
  · exact gap11_19_41_18
  · exact gap11_19_41_25
  · exact gap11_19_41_26
  · exact gap11_19_41_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_19_43_pl : PLift (Seeded case11_19_43) := ⟨
  start (g:=35) (k:=167) (n:=71871) (last:=57)
    (L:=[1, 3, 9, 11, 19, 27, 33, 43, 57]) (D:=[99, 129, 171, 209, 297, 387, 473, 513, 627, 817, 1161, 1419, 1881, 2451, 4257, 5643, 7353, 8987, 12771, 22059]) (by decide +kernel)⟩
theorem seed11_19_43 : Seeded case11_19_43 := seed11_19_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_19_43_pl : PLift (scanBoot case11_19_43 = true) := ⟨by decide +kernel⟩
theorem boot11_19_43 : scanBoot case11_19_43 = true := boot11_19_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_2_pl : PLift (scanGap case11_19_43 2 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_2 : scanGap case11_19_43 2 = true := gap11_19_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_5_pl : PLift (scanGap case11_19_43 5 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_5 : scanGap case11_19_43 5 = true := gap11_19_43_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_6_pl : PLift (scanGap case11_19_43 6 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_6 : scanGap case11_19_43 6 = true := gap11_19_43_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_7_pl : PLift (scanGap case11_19_43 7 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_7 : scanGap case11_19_43 7 = true := gap11_19_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_8_pl : PLift (scanGap case11_19_43 8 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_8 : scanGap case11_19_43 8 = true := gap11_19_43_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_16_pl : PLift (scanGap case11_19_43 16 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_16 : scanGap case11_19_43 16 = true := gap11_19_43_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_17_pl : PLift (scanGap case11_19_43 17 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_17 : scanGap case11_19_43 17 = true := gap11_19_43_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_18_pl : PLift (scanGap case11_19_43 18 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_18 : scanGap case11_19_43 18 = true := gap11_19_43_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_25_pl : PLift (scanGap case11_19_43 25 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_25 : scanGap case11_19_43 25 = true := gap11_19_43_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_26_pl : PLift (scanGap case11_19_43 26 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_26 : scanGap case11_19_43 26 = true := gap11_19_43_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_19_43_35_pl : PLift (scanGap case11_19_43 35 = true) := ⟨by decide +kernel⟩
theorem gap11_19_43_35 : scanGap case11_19_43 35 = true := gap11_19_43_35_pl.down

theorem scan11_19_43 : ScanOK case11_19_43 := ⟨boot11_19_43, fun z hz => by
  simp only [case11_19_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_19_43_2
  · exact gap11_19_43_5
  · exact gap11_19_43_6
  · exact gap11_19_43_7
  · exact gap11_19_43_8
  · exact gap11_19_43_16
  · exact gap11_19_43_17
  · exact gap11_19_43_18
  · exact gap11_19_43_25
  · exact gap11_19_43_26
  · exact gap11_19_43_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_23_29_pl : PLift (Seeded case11_23_29) := ⟨
  start (g:=58) (k:=146) (n:=59398) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 29, 33, 69]) (D:=[87, 99, 207, 253, 261, 297, 319, 621, 667, 759, 783, 957, 2001, 2277, 2871, 6003, 6831, 7337, 8613, 18009]) (by decide +kernel)⟩
theorem seed11_23_29 : Seeded case11_23_29 := seed11_23_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_23_29_pl : PLift (scanBoot case11_23_29 = true) := ⟨by decide +kernel⟩
theorem boot11_23_29 : scanBoot case11_23_29 = true := boot11_23_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_2_pl : PLift (scanGap case11_23_29 2 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_2 : scanGap case11_23_29 2 = true := gap11_23_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_5_pl : PLift (scanGap case11_23_29 5 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_5 : scanGap case11_23_29 5 = true := gap11_23_29_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_6_pl : PLift (scanGap case11_23_29 6 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_6 : scanGap case11_23_29 6 = true := gap11_23_29_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_7_pl : PLift (scanGap case11_23_29 7 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_7 : scanGap case11_23_29 7 = true := gap11_23_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_8_pl : PLift (scanGap case11_23_29 8 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_8 : scanGap case11_23_29 8 = true := gap11_23_29_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_16_pl : PLift (scanGap case11_23_29 16 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_16 : scanGap case11_23_29 16 = true := gap11_23_29_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_17_pl : PLift (scanGap case11_23_29 17 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_17 : scanGap case11_23_29 17 = true := gap11_23_29_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_23_29.v+1) 297 || (gapQ3 case11_23_29 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_23_29.v+1) 297 || (gapQ3 case11_23_29 18) 297 480) = true := gap11_23_29_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_18_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case11_23_29.v+1) 3267 || (gapQ3 case11_23_29 18) 3267 5320) = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_18_GL0h1_4 : (Nat.ble ((10^21-1)/case11_23_29.v+1) 3267 || (gapQ3 case11_23_29 18) 3267 5320) = true := gap11_23_29_18_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_18_GL0h2_5_pl : PLift (powLoop case11_23_29.p ((10^21-1)/case11_23_29.v+1) (gapQ3 case11_23_29 18) 28 3267 5320 40 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_18_GL0h2_5 : powLoop case11_23_29.p ((10^21-1)/case11_23_29.v+1) (gapQ3 case11_23_29 18) 28 3267 5320 40 = true := gap11_23_29_18_GL0h2_5_pl.down

theorem gap11_23_29_18_GL0h2_3 : powLoop case11_23_29.p ((10^21-1)/case11_23_29.v+1) (gapQ3 case11_23_29 18) 29 297 480 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_23_29_18_GL0h1_4 gap11_23_29_18_GL0h2_5

theorem gap11_23_29_18_gtop_1 : powLoop case11_23_29.p ((10^21-1)/case11_23_29.v+1) (gapQ3 case11_23_29 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_23_29_18_GL0h1_2 gap11_23_29_18_GL0h2_3

theorem gap11_23_29_18 : scanGap case11_23_29 18 = true := gap11_23_29_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_19_pl : PLift (scanGap case11_23_29 19 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_19 : scanGap case11_23_29 19 = true := gap11_23_29_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_22_pl : PLift (scanGap case11_23_29 22 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_22 : scanGap case11_23_29 22 = true := gap11_23_29_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_25_pl : PLift (scanGap case11_23_29 25 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_25 : scanGap case11_23_29 25 = true := gap11_23_29_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_29_58_pl : PLift (scanGap case11_23_29 58 = true) := ⟨by decide +kernel⟩
theorem gap11_23_29_58 : scanGap case11_23_29 58 = true := gap11_23_29_58_pl.down

theorem scan11_23_29 : ScanOK case11_23_29 := ⟨boot11_23_29, fun z hz => by
  simp only [case11_23_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_23_29_2
  · exact gap11_23_29_5
  · exact gap11_23_29_6
  · exact gap11_23_29_7
  · exact gap11_23_29_8
  · exact gap11_23_29_16
  · exact gap11_23_29_17
  · exact gap11_23_29_18
  · exact gap11_23_29_19
  · exact gap11_23_29_22
  · exact gap11_23_29_25
  · exact gap11_23_29_58
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_23_31_pl : PLift (Seeded case11_23_31) := ⟨
  start (g:=49) (k:=157) (n:=62713) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 31, 33, 69]) (D:=[93, 99, 207, 253, 279, 297, 341, 621, 713, 759, 837, 1023, 2139, 2277, 3069, 6417, 6831, 7843, 9207, 19251]) (by decide +kernel)⟩
theorem seed11_23_31 : Seeded case11_23_31 := seed11_23_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_23_31_pl : PLift (scanBoot case11_23_31 = true) := ⟨by decide +kernel⟩
theorem boot11_23_31 : scanBoot case11_23_31 = true := boot11_23_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_2_pl : PLift (scanGap case11_23_31 2 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_2 : scanGap case11_23_31 2 = true := gap11_23_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_5_pl : PLift (scanGap case11_23_31 5 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_5 : scanGap case11_23_31 5 = true := gap11_23_31_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_6_pl : PLift (scanGap case11_23_31 6 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_6 : scanGap case11_23_31 6 = true := gap11_23_31_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_7_pl : PLift (scanGap case11_23_31 7 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_7 : scanGap case11_23_31 7 = true := gap11_23_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_8_pl : PLift (scanGap case11_23_31 8 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_8 : scanGap case11_23_31 8 = true := gap11_23_31_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_16_pl : PLift (scanGap case11_23_31 16 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_16 : scanGap case11_23_31 16 = true := gap11_23_31_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_17_pl : PLift (scanGap case11_23_31 17 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_17 : scanGap case11_23_31 17 = true := gap11_23_31_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_23_31.v+1) 297 || (gapQ3 case11_23_31 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_23_31.v+1) 297 || (gapQ3 case11_23_31 18) 297 480) = true := gap11_23_31_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_18_GL0h2_3_pl : PLift (powLoop case11_23_31.p ((10^21-1)/case11_23_31.v+1) (gapQ3 case11_23_31 18) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_18_GL0h2_3 : powLoop case11_23_31.p ((10^21-1)/case11_23_31.v+1) (gapQ3 case11_23_31 18) 29 297 480 40 = true := gap11_23_31_18_GL0h2_3_pl.down

theorem gap11_23_31_18_gtop_1 : powLoop case11_23_31.p ((10^21-1)/case11_23_31.v+1) (gapQ3 case11_23_31 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_23_31_18_GL0h1_2 gap11_23_31_18_GL0h2_3

theorem gap11_23_31_18 : scanGap case11_23_31 18 = true := gap11_23_31_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_19_pl : PLift (scanGap case11_23_31 19 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_19 : scanGap case11_23_31 19 = true := gap11_23_31_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_22_pl : PLift (scanGap case11_23_31 22 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_22 : scanGap case11_23_31 22 = true := gap11_23_31_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_25_pl : PLift (scanGap case11_23_31 25 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_25 : scanGap case11_23_31 25 = true := gap11_23_31_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_29_pl : PLift (scanGap case11_23_31 29 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_29 : scanGap case11_23_31 29 = true := gap11_23_31_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_31_49_pl : PLift (scanGap case11_23_31 49 = true) := ⟨by decide +kernel⟩
theorem gap11_23_31_49 : scanGap case11_23_31 49 = true := gap11_23_31_49_pl.down

theorem scan11_23_31 : ScanOK case11_23_31 := ⟨boot11_23_31, fun z hz => by
  simp only [case11_23_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_23_31_2
  · exact gap11_23_31_5
  · exact gap11_23_31_6
  · exact gap11_23_31_7
  · exact gap11_23_31_8
  · exact gap11_23_31_16
  · exact gap11_23_31_17
  · exact gap11_23_31_18
  · exact gap11_23_31_19
  · exact gap11_23_31_22
  · exact gap11_23_31_25
  · exact gap11_23_31_29
  · exact gap11_23_31_49
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_23_37_pl : PLift (Seeded case11_23_37) := ⟨
  start (g:=55) (k:=157) (n:=72625) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 33, 37, 69]) (D:=[99, 111, 207, 253, 297, 333, 407, 621, 759, 851, 999, 1221, 2277, 2553, 3663, 6831, 7659, 9361, 10989, 22977]) (by decide +kernel)⟩
theorem seed11_23_37 : Seeded case11_23_37 := seed11_23_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_23_37_pl : PLift (scanBoot case11_23_37 = true) := ⟨by decide +kernel⟩
theorem boot11_23_37 : scanBoot case11_23_37 = true := boot11_23_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_2_pl : PLift (scanGap case11_23_37 2 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_2 : scanGap case11_23_37 2 = true := gap11_23_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_5_pl : PLift (scanGap case11_23_37 5 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_5 : scanGap case11_23_37 5 = true := gap11_23_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_6_pl : PLift (scanGap case11_23_37 6 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_6 : scanGap case11_23_37 6 = true := gap11_23_37_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_7_pl : PLift (scanGap case11_23_37 7 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_7 : scanGap case11_23_37 7 = true := gap11_23_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_8_pl : PLift (scanGap case11_23_37 8 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_8 : scanGap case11_23_37 8 = true := gap11_23_37_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_16_pl : PLift (scanGap case11_23_37 16 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_16 : scanGap case11_23_37 16 = true := gap11_23_37_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_17_pl : PLift (scanGap case11_23_37 17 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_17 : scanGap case11_23_37 17 = true := gap11_23_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_18_pl : PLift (scanGap case11_23_37 18 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_18 : scanGap case11_23_37 18 = true := gap11_23_37_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_19_pl : PLift (scanGap case11_23_37 19 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_19 : scanGap case11_23_37 19 = true := gap11_23_37_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_22_pl : PLift (scanGap case11_23_37 22 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_22 : scanGap case11_23_37 22 = true := gap11_23_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_25_pl : PLift (scanGap case11_23_37 25 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_25 : scanGap case11_23_37 25 = true := gap11_23_37_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_29_pl : PLift (scanGap case11_23_37 29 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_29 : scanGap case11_23_37 29 = true := gap11_23_37_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_37_55_pl : PLift (scanGap case11_23_37 55 = true) := ⟨by decide +kernel⟩
theorem gap11_23_37_55 : scanGap case11_23_37 55 = true := gap11_23_37_55_pl.down

theorem scan11_23_37 : ScanOK case11_23_37 := ⟨boot11_23_37, fun z hz => by
  simp only [case11_23_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_23_37_2
  · exact gap11_23_37_5
  · exact gap11_23_37_6
  · exact gap11_23_37_7
  · exact gap11_23_37_8
  · exact gap11_23_37_16
  · exact gap11_23_37_17
  · exact gap11_23_37_18
  · exact gap11_23_37_19
  · exact gap11_23_37_22
  · exact gap11_23_37_25
  · exact gap11_23_37_29
  · exact gap11_23_37_55
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_23_41_pl : PLift (Seeded case11_23_41) := ⟨
  start (g:=58) (k:=158) (n:=79234) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 33, 41, 69]) (D:=[99, 123, 207, 253, 297, 369, 451, 621, 759, 943, 1107, 1353, 2277, 2829, 4059, 6831, 8487, 10373, 12177, 25461]) (by decide +kernel)⟩
theorem seed11_23_41 : Seeded case11_23_41 := seed11_23_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_23_41_pl : PLift (scanBoot case11_23_41 = true) := ⟨by decide +kernel⟩
theorem boot11_23_41 : scanBoot case11_23_41 = true := boot11_23_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_2_pl : PLift (scanGap case11_23_41 2 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_2 : scanGap case11_23_41 2 = true := gap11_23_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_5_pl : PLift (scanGap case11_23_41 5 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_5 : scanGap case11_23_41 5 = true := gap11_23_41_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_6_pl : PLift (scanGap case11_23_41 6 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_6 : scanGap case11_23_41 6 = true := gap11_23_41_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_7_pl : PLift (scanGap case11_23_41 7 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_7 : scanGap case11_23_41 7 = true := gap11_23_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_8_pl : PLift (scanGap case11_23_41 8 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_8 : scanGap case11_23_41 8 = true := gap11_23_41_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_16_pl : PLift (scanGap case11_23_41 16 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_16 : scanGap case11_23_41 16 = true := gap11_23_41_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_17_pl : PLift (scanGap case11_23_41 17 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_17 : scanGap case11_23_41 17 = true := gap11_23_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_18_pl : PLift (scanGap case11_23_41 18 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_18 : scanGap case11_23_41 18 = true := gap11_23_41_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_19_pl : PLift (scanGap case11_23_41 19 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_19 : scanGap case11_23_41 19 = true := gap11_23_41_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_22_pl : PLift (scanGap case11_23_41 22 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_22 : scanGap case11_23_41 22 = true := gap11_23_41_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_25_pl : PLift (scanGap case11_23_41 25 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_25 : scanGap case11_23_41 25 = true := gap11_23_41_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_29_pl : PLift (scanGap case11_23_41 29 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_29 : scanGap case11_23_41 29 = true := gap11_23_41_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_49_pl : PLift (scanGap case11_23_41 49 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_49 : scanGap case11_23_41 49 = true := gap11_23_41_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_23_41_58_pl : PLift (scanGap case11_23_41 58 = true) := ⟨by decide +kernel⟩
theorem gap11_23_41_58 : scanGap case11_23_41 58 = true := gap11_23_41_58_pl.down

theorem scan11_23_41 : ScanOK case11_23_41 := ⟨boot11_23_41, fun z hz => by
  simp only [case11_23_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_23_41_2
  · exact gap11_23_41_5
  · exact gap11_23_41_6
  · exact gap11_23_41_7
  · exact gap11_23_41_8
  · exact gap11_23_41_16
  · exact gap11_23_41_17
  · exact gap11_23_41_18
  · exact gap11_23_41_19
  · exact gap11_23_41_22
  · exact gap11_23_41_25
  · exact gap11_23_41_29
  · exact gap11_23_41_49
  · exact gap11_23_41_58
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_29_31_pl : PLift (Seeded case11_29_31) := ⟨
  start (g:=26) (k:=84) (n:=75102) (last:=31)
    (L:=[1, 3, 9, 11, 27, 29, 31]) (D:=[33, 87, 93, 99, 261, 279, 297, 319, 341, 783, 837, 899, 957, 1023, 2697, 2871, 3069, 8091, 8613, 9207, 9889, 24273]) (by decide +kernel)⟩
theorem seed11_29_31 : Seeded case11_29_31 := seed11_29_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_29_31_pl : PLift (scanBoot case11_29_31 = true) := ⟨by decide +kernel⟩
theorem boot11_29_31 : scanBoot case11_29_31 = true := boot11_29_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_2_pl : PLift (scanGap case11_29_31 2 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_2 : scanGap case11_29_31 2 = true := gap11_29_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_5_pl : PLift (scanGap case11_29_31 5 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_5 : scanGap case11_29_31 5 = true := gap11_29_31_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_6_pl : PLift (scanGap case11_29_31 6 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_6 : scanGap case11_29_31 6 = true := gap11_29_31_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_7_pl : PLift (scanGap case11_29_31 7 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_7 : scanGap case11_29_31 7 = true := gap11_29_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_8_pl : PLift (scanGap case11_29_31 8 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_8 : scanGap case11_29_31 8 = true := gap11_29_31_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_16_pl : PLift (scanGap case11_29_31 16 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_16 : scanGap case11_29_31 16 = true := gap11_29_31_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_17_pl : PLift (scanGap case11_29_31 17 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_17 : scanGap case11_29_31 17 = true := gap11_29_31_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_18_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case11_29_31.v+1) 297 || (gapQ3 case11_29_31 18) 297 480) = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_18_GL0h1_2 : (Nat.ble ((10^21-1)/case11_29_31.v+1) 297 || (gapQ3 case11_29_31 18) 297 480) = true := gap11_29_31_18_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_18_GL0h2_3_pl : PLift (powLoop case11_29_31.p ((10^21-1)/case11_29_31.v+1) (gapQ3 case11_29_31 18) 29 297 480 40 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_18_GL0h2_3 : powLoop case11_29_31.p ((10^21-1)/case11_29_31.v+1) (gapQ3 case11_29_31 18) 29 297 480 40 = true := gap11_29_31_18_GL0h2_3_pl.down

theorem gap11_29_31_18_gtop_1 : powLoop case11_29_31.p ((10^21-1)/case11_29_31.v+1) (gapQ3 case11_29_31 18) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap11_29_31_18_GL0h1_2 gap11_29_31_18_GL0h2_3

theorem gap11_29_31_18 : scanGap case11_29_31 18 = true := gap11_29_31_18_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_19_pl : PLift (scanGap case11_29_31 19 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_19 : scanGap case11_29_31 19 = true := gap11_29_31_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_22_pl : PLift (scanGap case11_29_31 22 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_22 : scanGap case11_29_31 22 = true := gap11_29_31_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_25_pl : PLift (scanGap case11_29_31 25 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_25 : scanGap case11_29_31 25 = true := gap11_29_31_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_31_26_pl : PLift (scanGap case11_29_31 26 = true) := ⟨by decide +kernel⟩
theorem gap11_29_31_26 : scanGap case11_29_31 26 = true := gap11_29_31_26_pl.down

theorem scan11_29_31 : ScanOK case11_29_31 := ⟨boot11_29_31, fun z hz => by
  simp only [case11_29_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_29_31_2
  · exact gap11_29_31_5
  · exact gap11_29_31_6
  · exact gap11_29_31_7
  · exact gap11_29_31_8
  · exact gap11_29_31_16
  · exact gap11_29_31_17
  · exact gap11_29_31_18
  · exact gap11_29_31_19
  · exact gap11_29_31_22
  · exact gap11_29_31_25
  · exact gap11_29_31_26
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_29_37_pl : PLift (Seeded case11_29_37) := ⟨
  start (g:=95) (k:=612) (n:=86787) (last:=261)
    (L:=[1, 3, 9, 11, 27, 29, 33, 37, 87, 99, 111, 261]) (D:=[297, 319, 333, 407, 783, 957, 999, 1073, 1221, 2871, 3219, 3663, 8613, 9657, 10989, 11803, 28971]) (by decide +kernel)⟩
theorem seed11_29_37 : Seeded case11_29_37 := seed11_29_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_29_37_pl : PLift (scanBoot case11_29_37 = true) := ⟨by decide +kernel⟩
theorem boot11_29_37 : scanBoot case11_29_37 = true := boot11_29_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_2_pl : PLift (scanGap case11_29_37 2 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_2 : scanGap case11_29_37 2 = true := gap11_29_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_5_pl : PLift (scanGap case11_29_37 5 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_5 : scanGap case11_29_37 5 = true := gap11_29_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_6_pl : PLift (scanGap case11_29_37 6 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_6 : scanGap case11_29_37 6 = true := gap11_29_37_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_7_pl : PLift (scanGap case11_29_37 7 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_7 : scanGap case11_29_37 7 = true := gap11_29_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_8_pl : PLift (scanGap case11_29_37 8 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_8 : scanGap case11_29_37 8 = true := gap11_29_37_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_16_pl : PLift (scanGap case11_29_37 16 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_16 : scanGap case11_29_37 16 = true := gap11_29_37_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_17_pl : PLift (scanGap case11_29_37 17 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_17 : scanGap case11_29_37 17 = true := gap11_29_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_18_pl : PLift (scanGap case11_29_37 18 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_18 : scanGap case11_29_37 18 = true := gap11_29_37_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_19_pl : PLift (scanGap case11_29_37 19 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_19 : scanGap case11_29_37 19 = true := gap11_29_37_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_22_pl : PLift (scanGap case11_29_37 22 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_22 : scanGap case11_29_37 22 = true := gap11_29_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_25_pl : PLift (scanGap case11_29_37 25 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_25 : scanGap case11_29_37 25 = true := gap11_29_37_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_26_pl : PLift (scanGap case11_29_37 26 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_26 : scanGap case11_29_37 26 = true := gap11_29_37_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_35_pl : PLift (scanGap case11_29_37 35 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_35 : scanGap case11_29_37 35 = true := gap11_29_37_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_55_pl : PLift (scanGap case11_29_37 55 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_55 : scanGap case11_29_37 55 = true := gap11_29_37_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_29_37_95_pl : PLift (scanGap case11_29_37 95 = true) := ⟨by decide +kernel⟩
theorem gap11_29_37_95 : scanGap case11_29_37 95 = true := gap11_29_37_95_pl.down

theorem scan11_29_37 : ScanOK case11_29_37 := ⟨boot11_29_37, fun z hz => by
  simp only [case11_29_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_29_37_2
  · exact gap11_29_37_5
  · exact gap11_29_37_6
  · exact gap11_29_37_7
  · exact gap11_29_37_8
  · exact gap11_29_37_16
  · exact gap11_29_37_17
  · exact gap11_29_37_18
  · exact gap11_29_37_19
  · exact gap11_29_37_22
  · exact gap11_29_37_25
  · exact gap11_29_37_26
  · exact gap11_29_37_35
  · exact gap11_29_37_55
  · exact gap11_29_37_95
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed11_31_37_pl : PLift (Seeded case11_31_37) := ⟨
  start (g:=86) (k:=257) (n:=91530) (last:=99)
    (L:=[1, 3, 9, 11, 27, 31, 33, 37, 93, 99]) (D:=[111, 279, 297, 333, 341, 407, 837, 999, 1023, 1147, 1221, 3069, 3441, 3663, 9207, 10323, 10989, 12617, 30969]) (by decide +kernel)⟩
theorem seed11_31_37 : Seeded case11_31_37 := seed11_31_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot11_31_37_pl : PLift (scanBoot case11_31_37 = true) := ⟨by decide +kernel⟩
theorem boot11_31_37 : scanBoot case11_31_37 = true := boot11_31_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_2_pl : PLift (scanGap case11_31_37 2 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_2 : scanGap case11_31_37 2 = true := gap11_31_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_5_pl : PLift (scanGap case11_31_37 5 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_5 : scanGap case11_31_37 5 = true := gap11_31_37_5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_6_pl : PLift (scanGap case11_31_37 6 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_6 : scanGap case11_31_37 6 = true := gap11_31_37_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_7_pl : PLift (scanGap case11_31_37 7 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_7 : scanGap case11_31_37 7 = true := gap11_31_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_8_pl : PLift (scanGap case11_31_37 8 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_8 : scanGap case11_31_37 8 = true := gap11_31_37_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_16_pl : PLift (scanGap case11_31_37 16 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_16 : scanGap case11_31_37 16 = true := gap11_31_37_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_17_pl : PLift (scanGap case11_31_37 17 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_17 : scanGap case11_31_37 17 = true := gap11_31_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_18_pl : PLift (scanGap case11_31_37 18 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_18 : scanGap case11_31_37 18 = true := gap11_31_37_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_19_pl : PLift (scanGap case11_31_37 19 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_19 : scanGap case11_31_37 19 = true := gap11_31_37_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_22_pl : PLift (scanGap case11_31_37 22 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_22 : scanGap case11_31_37 22 = true := gap11_31_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_25_pl : PLift (scanGap case11_31_37 25 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_25 : scanGap case11_31_37 25 = true := gap11_31_37_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_26_pl : PLift (scanGap case11_31_37 26 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_26 : scanGap case11_31_37 26 = true := gap11_31_37_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_29_pl : PLift (scanGap case11_31_37 29 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_29 : scanGap case11_31_37 29 = true := gap11_31_37_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_66_pl : PLift (scanGap case11_31_37 66 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_66 : scanGap case11_31_37 66 = true := gap11_31_37_66_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap11_31_37_86_pl : PLift (scanGap case11_31_37 86 = true) := ⟨by decide +kernel⟩
theorem gap11_31_37_86 : scanGap case11_31_37 86 = true := gap11_31_37_86_pl.down

theorem scan11_31_37 : ScanOK case11_31_37 := ⟨boot11_31_37, fun z hz => by
  simp only [case11_31_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap11_31_37_2
  · exact gap11_31_37_5
  · exact gap11_31_37_6
  · exact gap11_31_37_7
  · exact gap11_31_37_8
  · exact gap11_31_37_16
  · exact gap11_31_37_17
  · exact gap11_31_37_18
  · exact gap11_31_37_19
  · exact gap11_31_37_22
  · exact gap11_31_37_25
  · exact gap11_31_37_26
  · exact gap11_31_37_29
  · exact gap11_31_37_66
  · exact gap11_31_37_86
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed11_17_19, scan11_17_19⟩, ⟨⟨seed11_17_23, scan11_17_23⟩, ⟨⟨seed11_17_29, scan11_17_29⟩, ⟨⟨seed11_17_31, scan11_17_31⟩, ⟨⟨seed11_17_37, scan11_17_37⟩, ⟨⟨seed11_17_41, scan11_17_41⟩, ⟨⟨seed11_17_43, scan11_17_43⟩, ⟨⟨seed11_19_23, scan11_19_23⟩, ⟨⟨seed11_19_29, scan11_19_29⟩, ⟨⟨seed11_19_31, scan11_19_31⟩, ⟨⟨seed11_19_37, scan11_19_37⟩, ⟨⟨seed11_19_41, scan11_19_41⟩, ⟨⟨seed11_19_43, scan11_19_43⟩, ⟨⟨seed11_23_29, scan11_23_29⟩, ⟨⟨seed11_23_31, scan11_23_31⟩, ⟨⟨seed11_23_37, scan11_23_37⟩, ⟨⟨seed11_23_41, scan11_23_41⟩, ⟨⟨seed11_29_31, scan11_29_31⟩, ⟨⟨seed11_29_37, scan11_29_37⟩, ⟨⟨seed11_31_37, scan11_31_37⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro b q exp3 hn5b hn7b h11b hn13b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b hn7b h11b hn13b bound odd abundant primitive card)
