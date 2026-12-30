import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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


def Covers35 (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ≠ 2 → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled35 (m : ℕ) : Prop :=
  ∃ n : ℕ, 34 * m ≤ 35 * n ∧ Covers35 m.properDivisors n

def Reserve35 (B p : ℕ) : Prop :=
  ∀ z : ℕ, 34 * B < 35 * z →
    ∃ v : ℕ, v ≤ z / p ∧ z / p - v ≠ 2 ∧
      ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ x ∈ T, x = z % p + v * p

private theorem lift35 {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled35 A) (hp : p.Prime) (reserve : Reserve35 B p) : Scaled35 (A * p) := by
  obtain ⟨n, le, hc⟩ := sc
  have pp := hp.pos
  refine ⟨n * p, by rw [← mul_assoc 34, ← mul_assoc 35]; exact Nat.mul_le_mul_right _ le, ?_⟩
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

private theorem lift_powers35 {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled35 A) (hp : p.Prime) (reserve : Reserve35 B p) (e : ℕ) : Scaled35 (A * p ^ e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact lift35 (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

private theorem rep_315t {t a q : ℕ} (ht_lo : 107 ≤ t) (ht_pr : t.Prime)
    (ha : ok315 a = true) (hq : ok315p q = true) :
    ∃ T ⊆ (315 * t).properDivisors, ∑ x ∈ T, x = a + q * t := by
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨Q, hQ, eQ⟩ := ok315p_sound hq
  have ht_pos : 0 < t := ht_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := by
    intro hd
    have hle : t ≤ 315 := Nat.le_of_dvd (by decide) hd
    have hchk : ∀ x ≤ 315, 107 ≤ x → x.Prime → ¬ x ∣ 315 := by decide +kernel
    exact hchk t hle ht_lo ht_pr hd
  have dis : Disjoint A (Q.image (· * t)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    have hd315 : x * t ∣ 315 := (Nat.mem_divisors.mp (hA hd)).1
    exact ht_nd315 ((dvd_mul_left t x).trans hd315)
  refine ⟨A ∪ Q.image (· * t), union_subset ?_ ?_, ?_⟩
  · intro d hd
    have hd315 : d ∣ 315 := (Nat.mem_divisors.mp (hA hd)).1
    have hd_le : d ≤ 315 := Nat.le_of_dvd (by decide) hd315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd315 t, by nlinarith⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨hx_dvd, hx_lt⟩ := Nat.mem_properDivisors.mp (hQ hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hx_dvd t, Nat.mul_lt_mul_of_pos_right hx_lt ht_pos⟩
  · rw [sum_union dis, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right ht_pos e), ← sum_mul, eA, eQ]

private theorem scaled35_315t {t : ℕ} (ht_lo : 107 ≤ t) (ht_hi : t ≤ 307) (ht_pr : t.Prime) :
    Scaled35 (315 * t) := by
  have ht_pos : 0 < t := ht_pr.pos
  have ht_not305 : t ≠ 305 := fun h => by subst h; exact absurd ht_pr (by norm_num)
  have ht2 : ok315 (t + 2) = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
  refine ⟨306 * t, by omega, ?_⟩
  intro z hz hne2
  let q0 := z / t
  let rem0 := z % t
  have hdiv : rem0 + q0 * t = z := by dsimp only [q0, rem0]; rw [mul_comm]; exact Nat.mod_add_div z t
  have hrem_lt : rem0 < t := Nat.mod_lt z ht_pos
  have hq0_le : q0 ≤ 306 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
  by_cases hrem2 : rem0 = 2
  · by_cases hq3 : q0 = 3
    · have hz_eq : z = 3 * t + 2 := by rw [hq3, hrem2] at hdiv; omega
      by_cases h2t : ok315 (2 * t + 2) = true
      · obtain ⟨T, hT, eT⟩ := rep_315t ht_lo ht_pr h2t (by decide : ok315p 1 = true)
        exact ⟨T, hT, by omega⟩
      · have h3t : ok315 (3 * t + 2) = true := by
          unfold ok315 at h2t ⊢; simp only [decide_eq_true_eq] at h2t ⊢; omega
        obtain ⟨T, hT, eT⟩ := rep_315t ht_lo ht_pr h3t (by decide : ok315p 0 = true)
        exact ⟨T, hT, by omega⟩
    · have hq0_pos : 1 ≤ q0 := by
        rcases Nat.eq_zero_or_pos q0 with hq0 | hpos
        · rw [hq0, zero_mul, add_zero] at hdiv; omega
        · exact hpos
      have hq' : ok315p (q0 - 1) = true := by unfold ok315p; simp only [decide_eq_true_eq]; omega
      obtain ⟨T, hT, eT⟩ := rep_315t ht_lo ht_pr ht2 hq'
      have heq : t + 2 + (q0 - 1) * t = z := by
        have h1 : (q0 - 1) * t + t = q0 * t := by rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hq0_pos)]
        omega
      exact ⟨T, hT, by omega⟩
  · by_cases hq2 : q0 = 2
    · have hz_eq : z = 2 * t + rem0 := by rw [hq2] at hdiv; omega
      by_cases h1t : ok315 (t + rem0) = true
      · obtain ⟨T, hT, eT⟩ := rep_315t ht_lo ht_pr h1t (by decide : ok315p 1 = true)
        exact ⟨T, hT, by omega⟩
      · have h2t : ok315 (2 * t + rem0) = true := by
          unfold ok315 at h1t ⊢; simp only [decide_eq_true_eq] at h1t ⊢; omega
        obtain ⟨T, hT, eT⟩ := rep_315t ht_lo ht_pr h2t (by decide : ok315p 0 = true)
        exact ⟨T, hT, by omega⟩
    · have ha : ok315 rem0 = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
      have hq : ok315p q0 = true := by unfold ok315p; simp only [decide_eq_true_eq]; omega
      obtain ⟨T, hT, eT⟩ := rep_315t ht_lo ht_pr ha hq
      exact ⟨T, hT, by omega⟩

private theorem reserve35_t {t : ℕ} (ht_lo : 107 ≤ t) (ht_hi : t ≤ 307) (ht_pr : t.Prime) :
    Reserve35 (315 * t) t := by
  have ht_pos : 0 < t := ht_pr.pos
  have ht_not305 : t ≠ 305 := fun h => by subst h; exact absurd ht_pr (by norm_num)
  have ht_nd315 : ¬ t ∣ 315 := by
    intro hd
    have hle : t ≤ 315 := Nat.le_of_dvd (by decide) hd
    have hchk : ∀ x ≤ 315, 107 ≤ x → x.Prime → ¬ x ∣ 315 := by decide +kernel
    exact hchk t hle ht_lo ht_pr hd
  intro z hz
  have hz_gt : 306 * t < z := by omega
  have hdiv_ge : 306 ≤ z / t := (Nat.le_div_iff_mul_le ht_pos).mpr (by omega)
  have hrem_lt : z % t < t := Nat.mod_lt z ht_pos
  have liftA : ∀ a, ok315 a = true → ∃ T ⊆ (315 * t).properDivisors, (∀ d ∈ T, ¬ t ∣ d) ∧ ∑ x ∈ T, x = a := by
    intro a ha
    obtain ⟨T, hT, eT⟩ := ok315_sound ha
    refine ⟨T, fun d hd => ?_, fun d hd htd => ht_nd315 (htd.trans (Nat.mem_divisors.mp (hT hd)).1), eT⟩
    have hd315 : d ∣ 315 := (Nat.mem_divisors.mp (hT hd)).1
    have hd_le : d ≤ 315 := Nat.le_of_dvd (by decide) hd315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd315 t, by nlinarith⟩
  by_cases hr2 : z % t = 2
  · have ht2 : ok315 (t + 2) = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
    obtain ⟨T, hT, hnd, eT⟩ := liftA (t + 2) ht2
    exact ⟨1, by omega, by omega, T, hT, hnd, by omega⟩
  · have ha : ok315 (z % t) = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
    obtain ⟨T, hT, hnd, eT⟩ := liftA (z % t) ha
    exact ⟨0, by omega, by omega, T, hT, hnd, by omega⟩

private theorem large_reserve35_g2 {B p : ℕ} (sc : Scaled35 B) (hp : p.Prime) (hp35 : 35 ≤ p)
    (size : 36 * p ≤ 17 * B) (nd : ¬ p ∣ B) : Reserve35 B p := by
  intro z hz
  obtain ⟨n, hle, cov⟩ := sc
  have hp_pos : 0 < p := hp.pos
  have h2p2_le : 2 * p + 2 ≤ n := by omega
  have h2p2_lt : 2 * p + 2 < z := by omega
  have hdiv_ge2 : 2 ≤ z / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
  have hrem_lt : z % p < p := Nat.mod_lt z hp_pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  by_cases hr2 : z % p = 2
  · have hdiv_ge3 : 3 ≤ z / p := by
      have hmd := Nat.mod_add_div z p
      have : 2 * p + 2 < 2 + p * (z / p) := by omega
      have : 2 * p < p * (z / p) := by omega
      have : 2 < z / p := by nlinarith
      omega
    by_cases hd3 : z / p = 3
    · obtain ⟨T, hT, eT⟩ := cov (z % p + 2 * p) (by omega) (by omega)
      exact ⟨2, by omega, by omega, T, hT, hnd T hT, eT⟩
    · obtain ⟨T, hT, eT⟩ := cov (z % p + 1 * p) (by omega) (by omega)
      exact ⟨1, by omega, by omega, T, hT, hnd T hT, eT⟩
  · by_cases hd2 : z / p = 2
    · obtain ⟨T, hT, eT⟩ := cov (z % p + 1 * p) (by omega) (by omega)
      exact ⟨1, by omega, by omega, T, hT, hnd T hT, eT⟩
    · obtain ⟨T, hT, eT⟩ := cov (z % p + 0 * p) (by omega) (by omega)
      exact ⟨0, by omega, by omega, T, hT, hnd T hT, eT⟩

theorem scale_tail35 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled35 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 35 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 7)
    (fuel : 47000000000 ≤ m * 35 ^ i) (ok : m < 47000000000 → bootFrac 36 17 47000000000 7 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled35 (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have powL : 35 ≤ t ^ e := (show 35 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := widthFrac (by decide : 0 < 36) (by decide : 0 < 17) (by norm_num : 36 * 10^21 ≤ 17 * 47000000000 * 47000000000)
      ok df fit len nlt ab
    have bank := large_reserve35_g2 sc tp (by omega) w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers35 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 47000000000 ≤ m * t ^ e * 35 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (35^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (35^j) powL)
        have h2 : m * (35 * 35^j) = m * 35^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 35^j) = m * t^e * 35^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 47000000000 → bootFrac 36 17 47000000000 7 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootFrac_extend (ok h) df h mp bt tp ep (by omega) (by norm_num) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

theorem solve_Lo_prime {t e : ℕ} {xs : Coordinates}
    (ht_pr : t.Prime) (ht_lo : 107 ≤ t) (ht_hi : t ≤ 307) (he : 1 ≤ e)
    (fit : TailFits (t + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * t ^ e * number xs < 10^21)
    (hab : 2 * (315 * t ^ e * number xs) < 624 * powerSum t e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * t ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum t e * divisorSum xs - 2 * (315 * t ^ e * number xs)) ≤ 315 * t ^ e * number xs)
    (hE12 : (624 * powerSum t e * divisorSum xs - 2 * (315 * t ^ e * number xs)) % 12 = 6)
    (hboot : powers t 47000000000 315 624 (bootFrac 36 17 47000000000 7 6 (t + 2)) = true) :
    ∃ T ⊆ (315 * t ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum t e * divisorSum xs - 2 * (315 * t ^ e * number xs) := by
  have ht_pos : 0 < t := ht_pr.pos
  have hbase : Scaled35 (315 * t) := scaled35_315t ht_lo ht_hi ht_pr
  have st := lift_powers35 (dvd_refl _) (by positivity) hbase ht_pr (reserve35_t ht_lo ht_hi ht_pr) (e - 1)
  have hsc0 : Scaled35 (315 * t ^ e) := by
    have et' : t ^ e = t * t ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    rw [et']; convert st using 1; ring
  have hmp : 0 < 315 * t ^ e := by positivity
  have hpref : Prefix (t + 2) (315 * t ^ e) (624 * powerSum t e) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h7 := h5.extend (j := 1) (by decide : 5 + 2 ≤ 7) (by decide : Nat.Prime 7)
    have ht' := h7.extend (j := e) (by omega : 7 + 2 ≤ t) ht_pr
    simpa only [one_mul, show (3^2 * 5^1 * 7^1 : ℕ) = 315 by decide,
      show powerSum 3 2 * powerSum 5 1 * powerSum 7 1 = 624 by decide] using ht'
  have hfuel : 47000000000 ≤ 315 * t ^ e * 35 ^ 6 := by
    have hte : 107 ≤ t ^ e := ht_lo.trans (Nat.le_self_pow (by omega) t)
    have h1 : 315 * 107 * 35 ^ 6 ≤ 315 * t ^ e * 35 ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 315 hte)
    have h2 : 47000000000 ≤ 315 * 107 * 35 ^ 6 := by norm_num
    exact h2.trans h1
  have hok : 315 * t ^ e < 47000000000 → bootFrac 36 17 47000000000 7 6 (t + 2) (315 * t ^ e) (624 * powerSum t e) = true :=
    fun hlt => powers_sound (by omega) he (by decide) (by norm_num) hlt hboot
  obtain ⟨u, hu, hcov_n⟩ := scale_tail35 hsc0 hmp hpref (by omega) fit lu hfuel hok hnlt hab hprim
  let z := 624 * powerSum t e * divisorSum xs - 2 * (315 * t ^ e * number xs)
  exact hcov_n z (by dsimp only [z]; omega) (by dsimp only [z]; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_3_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 4 225 = true) := ⟨by decide +kernel⟩
theorem bf_bo_3 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 4 225 = true := bf_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_4_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 9 233 = true) := ⟨by decide +kernel⟩
theorem bf_bo_4 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 9 233 = true := bf_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_5_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 9 251 = true) := ⟨by decide +kernel⟩
theorem bf_bo_5 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 9 251 = true := bf_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_6_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 6 269 = true) := ⟨by decide +kernel⟩
theorem bf_bo_6 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 6 269 = true := bf_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_7_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 13 281 = true) := ⟨by decide +kernel⟩
theorem bf_bo_7 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 13 281 = true := bf_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_8_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 12 307 = true) := ⟨by decide +kernel⟩
theorem bf_bo_8 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 12 307 = true := bf_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_9_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 14 331 = true) := ⟨by decide +kernel⟩
theorem bf_bo_9 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 14 331 = true := bf_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_10_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 15 359 = true) := ⟨by decide +kernel⟩
theorem bf_bo_10 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 15 359 = true := bf_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_11_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 21 389 = true) := ⟨by decide +kernel⟩
theorem bf_bo_11 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 21 389 = true := bf_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_12_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 16 431 = true) := ⟨by decide +kernel⟩
theorem bf_bo_12 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 16 431 = true := bf_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_13_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 30 463 = true) := ⟨by decide +kernel⟩
theorem bf_bo_13 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 30 463 = true := bf_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_14_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 42 523 = true) := ⟨by decide +kernel⟩
theorem bf_bo_14 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 42 523 = true := bf_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_15_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 75 607 = true) := ⟨by decide +kernel⟩
theorem bf_bo_15 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 75 607 = true := bf_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_16_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 114 757 = true) := ⟨by decide +kernel⟩
theorem bf_bo_16 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 114 757 = true := bf_bo_16_pl.down
theorem bf_bc_17 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 13 225 = true := testOdd_split_eq (by decide) (by decide) bf_bo_3 bf_bo_4
theorem bf_bc_18 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 22 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_17 bf_bo_5
theorem bf_bc_19 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 28 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_18 bf_bo_6
theorem bf_bc_20 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 41 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_19 bf_bo_7
theorem bf_bc_21 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 53 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_20 bf_bo_8
theorem bf_bc_22 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 67 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_21 bf_bo_9
theorem bf_bc_23 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 82 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_22 bf_bo_10
theorem bf_bc_24 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 103 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_23 bf_bo_11
theorem bf_bc_25 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 119 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_24 bf_bo_12
theorem bf_bc_26 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 149 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_25 bf_bo_13
theorem bf_bc_27 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 191 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_26 bf_bo_14
theorem bf_bc_28 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 266 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_27 bf_bo_15
theorem bf_bc_29 : testOdd (bootFracStep 36 17 47000000000 7 5 70245 139776) 380 225 = true := testOdd_split_eq (by decide) (by decide) bf_bc_28 bf_bo_16
theorem pl_eb_2 : bootFrac 36 17 47000000000 7 6 225 70245 139776 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_29
theorem pl_h1_1 : (Nat.ble 47000000000 70245 || (bootFrac 36 17 47000000000 7 6 (223+2)) 70245 139776) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_30_pl : PLift (powLoop 223 47000000000 (bootFrac 36 17 47000000000 7 6 (223+2)) 29 70245 139776 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_30 : powLoop 223 47000000000 (bootFrac 36 17 47000000000 7 6 (223+2)) 29 70245 139776 624 = true := pl_h2_30_pl.down
theorem cert_boot_t223 : powLoop 223 47000000000 (bootFrac 36 17 47000000000 7 6 (223+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_33_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 6 229 = true) := ⟨by decide +kernel⟩
theorem bf_bo_33 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 6 229 = true := bf_bo_33_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_34_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 11 241 = true) := ⟨by decide +kernel⟩
theorem bf_bo_34 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 11 241 = true := bf_bo_34_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_35_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 7 263 = true) := ⟨by decide +kernel⟩
theorem bf_bo_35 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 7 263 = true := bf_bo_35_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_36_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 8 277 = true) := ⟨by decide +kernel⟩
theorem bf_bo_36 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 8 277 = true := bf_bo_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_37_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 12 293 = true) := ⟨by decide +kernel⟩
theorem bf_bo_37 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 12 293 = true := bf_bo_37_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_38_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 18 317 = true) := ⟨by decide +kernel⟩
theorem bf_bo_38 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 18 317 = true := bf_bo_38_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_39_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 15 353 = true) := ⟨by decide +kernel⟩
theorem bf_bo_39 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 15 353 = true := bf_bo_39_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_40_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 19 383 = true) := ⟨by decide +kernel⟩
theorem bf_bo_40 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 19 383 = true := bf_bo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_41_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 21 421 = true) := ⟨by decide +kernel⟩
theorem bf_bo_41 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 21 421 = true := bf_bo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_42_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 30 463 = true) := ⟨by decide +kernel⟩
theorem bf_bo_42 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 30 463 = true := bf_bo_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_43_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 42 523 = true) := ⟨by decide +kernel⟩
theorem bf_bo_43 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 42 523 = true := bf_bo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_44_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 90 607 = true) := ⟨by decide +kernel⟩
theorem bf_bo_44 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 90 607 = true := bf_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_45_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 92 787 = true) := ⟨by decide +kernel⟩
theorem bf_bo_45 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 92 787 = true := bf_bo_45_pl.down
theorem bf_bc_46 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 17 229 = true := testOdd_split_eq (by decide) (by decide) bf_bo_33 bf_bo_34
theorem bf_bc_47 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 24 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_46 bf_bo_35
theorem bf_bc_48 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 32 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_47 bf_bo_36
theorem bf_bc_49 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 44 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_48 bf_bo_37
theorem bf_bc_50 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 62 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_49 bf_bo_38
theorem bf_bc_51 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 77 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_50 bf_bo_39
theorem bf_bc_52 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 96 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_51 bf_bo_40
theorem bf_bc_53 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 117 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_52 bf_bo_41
theorem bf_bc_54 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 147 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_53 bf_bo_42
theorem bf_bc_55 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 189 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_54 bf_bo_43
theorem bf_bc_56 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 279 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_55 bf_bo_44
theorem bf_bc_57 : testOdd (bootFracStep 36 17 47000000000 7 5 71505 142272) 371 229 = true := testOdd_split_eq (by decide) (by decide) bf_bc_56 bf_bo_45
theorem pl_eb_32 : bootFrac 36 17 47000000000 7 6 229 71505 142272 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_57
theorem pl_h1_31 : (Nat.ble 47000000000 71505 || (bootFrac 36 17 47000000000 7 6 (227+2)) 71505 142272) = true := or_right_true pl_eb_32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_58_pl : PLift (powLoop 227 47000000000 (bootFrac 36 17 47000000000 7 6 (227+2)) 29 71505 142272 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_58 : powLoop 227 47000000000 (bootFrac 36 17 47000000000 7 6 (227+2)) 29 71505 142272 624 = true := pl_h2_58_pl.down
theorem cert_boot_t227 : powLoop 227 47000000000 (bootFrac 36 17 47000000000 7 6 (227+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_31 pl_h2_58
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_61_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 10 231 = true) := ⟨by decide +kernel⟩
theorem bf_bo_61 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 10 231 = true := bf_bo_61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_62_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 9 251 = true) := ⟨by decide +kernel⟩
theorem bf_bo_62 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 9 251 = true := bf_bo_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_63_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 6 269 = true) := ⟨by decide +kernel⟩
theorem bf_bo_63 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 6 269 = true := bf_bo_63_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_64_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 15 281 = true) := ⟨by decide +kernel⟩
theorem bf_bo_64 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 15 281 = true := bf_bo_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_65_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 13 311 = true) := ⟨by decide +kernel⟩
theorem bf_bo_65 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 13 311 = true := bf_bo_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_66_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 15 337 = true) := ⟨by decide +kernel⟩
theorem bf_bo_66 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 15 337 = true := bf_bo_66_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_67_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 17 367 = true) := ⟨by decide +kernel⟩
theorem bf_bo_67 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 17 367 = true := bf_bo_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_68_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 21 401 = true) := ⟨by decide +kernel⟩
theorem bf_bo_68 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 21 401 = true := bf_bo_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_69_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 24 443 = true) := ⟨by decide +kernel⟩
theorem bf_bo_69 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 24 443 = true := bf_bo_69_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_70_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 39 491 = true) := ⟨by decide +kernel⟩
theorem bf_bo_70 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 39 491 = true := bf_bo_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_71_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 42 569 = true) := ⟨by decide +kernel⟩
theorem bf_bo_71 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 42 569 = true := bf_bo_71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_72_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 156 653 = true) := ⟨by decide +kernel⟩
theorem bf_bo_72 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 156 653 = true := bf_bo_72_pl.down
theorem bf_bc_73 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 19 231 = true := testOdd_split_eq (by decide) (by decide) bf_bo_61 bf_bo_62
theorem bf_bc_74 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 25 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_73 bf_bo_63
theorem bf_bc_75 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 40 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_74 bf_bo_64
theorem bf_bc_76 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 53 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_75 bf_bo_65
theorem bf_bc_77 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 68 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_76 bf_bo_66
theorem bf_bc_78 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 85 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_77 bf_bo_67
theorem bf_bc_79 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 106 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_78 bf_bo_68
theorem bf_bc_80 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 130 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_79 bf_bo_69
theorem bf_bc_81 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 169 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_80 bf_bo_70
theorem bf_bc_82 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 211 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_81 bf_bo_71
theorem bf_bc_83 : testOdd (bootFracStep 36 17 47000000000 7 5 72135 143520) 367 231 = true := testOdd_split_eq (by decide) (by decide) bf_bc_82 bf_bo_72
theorem pl_eb_60 : bootFrac 36 17 47000000000 7 6 231 72135 143520 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_83
theorem pl_h1_59 : (Nat.ble 47000000000 72135 || (bootFrac 36 17 47000000000 7 6 (229+2)) 72135 143520) = true := or_right_true pl_eb_60
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_84_pl : PLift (powLoop 229 47000000000 (bootFrac 36 17 47000000000 7 6 (229+2)) 29 72135 143520 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_84 : powLoop 229 47000000000 (bootFrac 36 17 47000000000 7 6 (229+2)) 29 72135 143520 624 = true := pl_h2_84_pl.down
theorem cert_boot_t229 : powLoop 229 47000000000 (bootFrac 36 17 47000000000 7 6 (229+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_59 pl_h2_84
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_87_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 11 235 = true) := ⟨by decide +kernel⟩
theorem bf_bo_87 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 11 235 = true := bf_bo_87_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_88_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 7 257 = true) := ⟨by decide +kernel⟩
theorem bf_bo_88 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 7 257 = true := bf_bo_88_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_89_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 6 271 = true) := ⟨by decide +kernel⟩
theorem bf_bo_89 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 6 271 = true := bf_bo_89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_90_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 15 283 = true) := ⟨by decide +kernel⟩
theorem bf_bo_90 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 15 283 = true := bf_bo_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_91_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 18 313 = true) := ⟨by decide +kernel⟩
theorem bf_bo_91 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 18 313 = true := bf_bo_91_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_92_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 17 349 = true) := ⟨by decide +kernel⟩
theorem bf_bo_92 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 17 349 = true := bf_bo_92_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_93_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 24 383 = true) := ⟨by decide +kernel⟩
theorem bf_bo_93 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 24 383 = true := bf_bo_93_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_94_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 18 431 = true) := ⟨by decide +kernel⟩
theorem bf_bo_94 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 18 431 = true := bf_bo_94_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_95_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 40 467 = true) := ⟨by decide +kernel⟩
theorem bf_bo_95 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 40 467 = true := bf_bo_95_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_96_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 42 547 = true) := ⟨by decide +kernel⟩
theorem bf_bo_96 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 42 547 = true := bf_bo_96_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_97_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 160 631 = true) := ⟨by decide +kernel⟩
theorem bf_bo_97 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 160 631 = true := bf_bo_97_pl.down
theorem bf_bc_98 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 18 235 = true := testOdd_split_eq (by decide) (by decide) bf_bo_87 bf_bo_88
theorem bf_bc_99 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 24 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_98 bf_bo_89
theorem bf_bc_100 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 39 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_99 bf_bo_90
theorem bf_bc_101 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 57 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_100 bf_bo_91
theorem bf_bc_102 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 74 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_101 bf_bo_92
theorem bf_bc_103 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 98 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_102 bf_bo_93
theorem bf_bc_104 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 116 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_103 bf_bo_94
theorem bf_bc_105 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 156 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_104 bf_bo_95
theorem bf_bc_106 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 198 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_105 bf_bo_96
theorem bf_bc_107 : testOdd (bootFracStep 36 17 47000000000 7 5 73395 146016) 358 235 = true := testOdd_split_eq (by decide) (by decide) bf_bc_106 bf_bo_97
theorem pl_eb_86 : bootFrac 36 17 47000000000 7 6 235 73395 146016 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_107
theorem pl_h1_85 : (Nat.ble 47000000000 73395 || (bootFrac 36 17 47000000000 7 6 (233+2)) 73395 146016) = true := or_right_true pl_eb_86
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_108_pl : PLift (powLoop 233 47000000000 (bootFrac 36 17 47000000000 7 6 (233+2)) 29 73395 146016 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_108 : powLoop 233 47000000000 (bootFrac 36 17 47000000000 7 6 (233+2)) 29 73395 146016 624 = true := pl_h2_108_pl.down
theorem cert_boot_t233 : powLoop 233 47000000000 (bootFrac 36 17 47000000000 7 6 (233+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_85 pl_h2_108
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_111_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 11 241 = true) := ⟨by decide +kernel⟩
theorem bf_bo_111 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 11 241 = true := bf_bo_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_112_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 7 263 = true) := ⟨by decide +kernel⟩
theorem bf_bo_112 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 7 263 = true := bf_bo_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_113_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 15 277 = true) := ⟨by decide +kernel⟩
theorem bf_bo_113 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 15 277 = true := bf_bo_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_114_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 15 307 = true) := ⟨by decide +kernel⟩
theorem bf_bo_114 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 15 307 = true := bf_bo_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_115_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 18 337 = true) := ⟨by decide +kernel⟩
theorem bf_bo_115 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 18 337 = true := bf_bo_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_116_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 23 373 = true) := ⟨by decide +kernel⟩
theorem bf_bo_116 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 23 373 = true := bf_bo_116_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_117_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 21 419 = true) := ⟨by decide +kernel⟩
theorem bf_bo_117 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 21 419 = true := bf_bo_117_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_118_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 31 461 = true) := ⟨by decide +kernel⟩
theorem bf_bo_118 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 31 461 = true := bf_bo_118_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_119_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 47 523 = true) := ⟨by decide +kernel⟩
theorem bf_bo_119 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 47 523 = true := bf_bo_119_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_120_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 157 617 = true) := ⟨by decide +kernel⟩
theorem bf_bo_120 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 157 617 = true := bf_bo_120_pl.down
theorem bf_bc_121 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 18 241 = true := testOdd_split_eq (by decide) (by decide) bf_bo_111 bf_bo_112
theorem bf_bc_122 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 33 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_121 bf_bo_113
theorem bf_bc_123 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 48 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_122 bf_bo_114
theorem bf_bc_124 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 66 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_123 bf_bo_115
theorem bf_bc_125 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 89 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_124 bf_bo_116
theorem bf_bc_126 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 110 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_125 bf_bo_117
theorem bf_bc_127 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 141 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_126 bf_bo_118
theorem bf_bc_128 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 188 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_127 bf_bo_119
theorem bf_bc_129 : testOdd (bootFracStep 36 17 47000000000 7 5 75285 149760) 345 241 = true := testOdd_split_eq (by decide) (by decide) bf_bc_128 bf_bo_120
theorem pl_eb_110 : bootFrac 36 17 47000000000 7 6 241 75285 149760 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_129
theorem pl_h1_109 : (Nat.ble 47000000000 75285 || (bootFrac 36 17 47000000000 7 6 (239+2)) 75285 149760) = true := or_right_true pl_eb_110
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_130_pl : PLift (powLoop 239 47000000000 (bootFrac 36 17 47000000000 7 6 (239+2)) 29 75285 149760 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_130 : powLoop 239 47000000000 (bootFrac 36 17 47000000000 7 6 (239+2)) 29 75285 149760 624 = true := pl_h2_130_pl.down
theorem cert_boot_t239 : powLoop 239 47000000000 (bootFrac 36 17 47000000000 7 6 (239+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_109 pl_h2_130
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_133_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 13 243 = true) := ⟨by decide +kernel⟩
theorem bf_bo_133 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 13 243 = true := bf_bo_133_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_134_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 6 269 = true) := ⟨by decide +kernel⟩
theorem bf_bo_134 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 6 269 = true := bf_bo_134_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_135_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 15 281 = true) := ⟨by decide +kernel⟩
theorem bf_bo_135 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 15 281 = true := bf_bo_135_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_136_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 18 311 = true) := ⟨by decide +kernel⟩
theorem bf_bo_136 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 18 311 = true := bf_bo_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_137_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 16 347 = true) := ⟨by decide +kernel⟩
theorem bf_bo_137 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 16 347 = true := bf_bo_137_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_138_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 21 379 = true) := ⟨by decide +kernel⟩
theorem bf_bo_138 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 21 379 = true := bf_bo_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_139_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 23 421 = true) := ⟨by decide +kernel⟩
theorem bf_bo_139 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 23 421 = true := bf_bo_139_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_140_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 45 467 = true) := ⟨by decide +kernel⟩
theorem bf_bo_140 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 45 467 = true := bf_bo_140_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_141_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 48 557 = true) := ⟨by decide +kernel⟩
theorem bf_bo_141 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 48 557 = true := bf_bo_141_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_142_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 136 653 = true) := ⟨by decide +kernel⟩
theorem bf_bo_142 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 136 653 = true := bf_bo_142_pl.down
theorem bf_bc_143 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 19 243 = true := testOdd_split_eq (by decide) (by decide) bf_bo_133 bf_bo_134
theorem bf_bc_144 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 34 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_143 bf_bo_135
theorem bf_bc_145 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 52 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_144 bf_bo_136
theorem bf_bc_146 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 68 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_145 bf_bo_137
theorem bf_bc_147 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 89 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_146 bf_bo_138
theorem bf_bc_148 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 112 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_147 bf_bo_139
theorem bf_bc_149 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 157 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_148 bf_bo_140
theorem bf_bc_150 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 205 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_149 bf_bo_141
theorem bf_bc_151 : testOdd (bootFracStep 36 17 47000000000 7 5 75915 151008) 341 243 = true := testOdd_split_eq (by decide) (by decide) bf_bc_150 bf_bo_142
theorem pl_eb_132 : bootFrac 36 17 47000000000 7 6 243 75915 151008 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_151
theorem pl_h1_131 : (Nat.ble 47000000000 75915 || (bootFrac 36 17 47000000000 7 6 (241+2)) 75915 151008) = true := or_right_true pl_eb_132
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_152_pl : PLift (powLoop 241 47000000000 (bootFrac 36 17 47000000000 7 6 (241+2)) 29 75915 151008 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_152 : powLoop 241 47000000000 (bootFrac 36 17 47000000000 7 6 (241+2)) 29 75915 151008 624 = true := pl_h2_152_pl.down
theorem cert_boot_t241 : powLoop 241 47000000000 (bootFrac 36 17 47000000000 7 6 (241+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_131 pl_h2_152
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_155_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 12 253 = true) := ⟨by decide +kernel⟩
theorem bf_bo_155 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 12 253 = true := bf_bo_155_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_156_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 15 277 = true) := ⟨by decide +kernel⟩
theorem bf_bo_156 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 15 277 = true := bf_bo_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_157_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 15 307 = true) := ⟨by decide +kernel⟩
theorem bf_bo_157 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 15 307 = true := bf_bo_157_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_158_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 18 337 = true) := ⟨by decide +kernel⟩
theorem bf_bo_158 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 18 337 = true := bf_bo_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_159_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 24 373 = true) := ⟨by decide +kernel⟩
theorem bf_bo_159 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 24 373 = true := bf_bo_159_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_160_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 23 421 = true) := ⟨by decide +kernel⟩
theorem bf_bo_160 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 23 421 = true := bf_bo_160_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_161_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 48 467 = true) := ⟨by decide +kernel⟩
theorem bf_bo_161 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 48 467 = true := bf_bo_161_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_162_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 60 563 = true) := ⟨by decide +kernel⟩
theorem bf_bo_162 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 60 563 = true := bf_bo_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_163_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 109 683 = true) := ⟨by decide +kernel⟩
theorem bf_bo_163 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 109 683 = true := bf_bo_163_pl.down
theorem bf_bc_164 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 27 253 = true := testOdd_split_eq (by decide) (by decide) bf_bo_155 bf_bo_156
theorem bf_bc_165 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 42 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_164 bf_bo_157
theorem bf_bc_166 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 60 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_165 bf_bo_158
theorem bf_bc_167 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 84 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_166 bf_bo_159
theorem bf_bc_168 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 107 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_167 bf_bo_160
theorem bf_bc_169 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 155 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_168 bf_bo_161
theorem bf_bc_170 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 215 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_169 bf_bo_162
theorem bf_bc_171 : testOdd (bootFracStep 36 17 47000000000 7 5 79065 157248) 324 253 = true := testOdd_split_eq (by decide) (by decide) bf_bc_170 bf_bo_163
theorem pl_eb_154 : bootFrac 36 17 47000000000 7 6 253 79065 157248 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_171
theorem pl_h1_153 : (Nat.ble 47000000000 79065 || (bootFrac 36 17 47000000000 7 6 (251+2)) 79065 157248) = true := or_right_true pl_eb_154
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_172_pl : PLift (powLoop 251 47000000000 (bootFrac 36 17 47000000000 7 6 (251+2)) 29 79065 157248 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_172 : powLoop 251 47000000000 (bootFrac 36 17 47000000000 7 6 (251+2)) 29 79065 157248 624 = true := pl_h2_172_pl.down
theorem cert_boot_t251 : powLoop 251 47000000000 (bootFrac 36 17 47000000000 7 6 (251+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_153 pl_h2_172
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_175_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 11 259 = true) := ⟨by decide +kernel⟩
theorem bf_bo_175 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 11 259 = true := bf_bo_175_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_176_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 16 281 = true) := ⟨by decide +kernel⟩
theorem bf_bo_176 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 16 281 = true := bf_bo_176_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_177_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 20 313 = true) := ⟨by decide +kernel⟩
theorem bf_bo_177 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 20 313 = true := bf_bo_177_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_178_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 22 353 = true) := ⟨by decide +kernel⟩
theorem bf_bo_178 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 22 353 = true := bf_bo_178_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_179_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 26 397 = true) := ⟨by decide +kernel⟩
theorem bf_bo_179 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 26 397 = true := bf_bo_179_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_180_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 36 449 = true) := ⟨by decide +kernel⟩
theorem bf_bo_180 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 36 449 = true := bf_bo_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_181_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 55 521 = true) := ⟨by decide +kernel⟩
theorem bf_bo_181 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 55 521 = true := bf_bo_181_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_182_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 127 631 = true) := ⟨by decide +kernel⟩
theorem bf_bo_182 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 127 631 = true := bf_bo_182_pl.down
theorem bf_bc_183 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 27 259 = true := testOdd_split_eq (by decide) (by decide) bf_bo_175 bf_bo_176
theorem bf_bc_184 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 47 259 = true := testOdd_split_eq (by decide) (by decide) bf_bc_183 bf_bo_177
theorem bf_bc_185 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 69 259 = true := testOdd_split_eq (by decide) (by decide) bf_bc_184 bf_bo_178
theorem bf_bc_186 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 95 259 = true := testOdd_split_eq (by decide) (by decide) bf_bc_185 bf_bo_179
theorem bf_bc_187 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 131 259 = true := testOdd_split_eq (by decide) (by decide) bf_bc_186 bf_bo_180
theorem bf_bc_188 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 186 259 = true := testOdd_split_eq (by decide) (by decide) bf_bc_187 bf_bo_181
theorem bf_bc_189 : testOdd (bootFracStep 36 17 47000000000 7 5 80955 160992) 313 259 = true := testOdd_split_eq (by decide) (by decide) bf_bc_188 bf_bo_182
theorem pl_eb_174 : bootFrac 36 17 47000000000 7 6 259 80955 160992 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_189
theorem pl_h1_173 : (Nat.ble 47000000000 80955 || (bootFrac 36 17 47000000000 7 6 (257+2)) 80955 160992) = true := or_right_true pl_eb_174
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_190_pl : PLift (powLoop 257 47000000000 (bootFrac 36 17 47000000000 7 6 (257+2)) 29 80955 160992 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_190 : powLoop 257 47000000000 (bootFrac 36 17 47000000000 7 6 (257+2)) 29 80955 160992 624 = true := pl_h2_190_pl.down
theorem cert_boot_t257 : powLoop 257 47000000000 (bootFrac 36 17 47000000000 7 6 (257+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_173 pl_h2_190
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_193_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 9 265 = true) := ⟨by decide +kernel⟩
theorem bf_bo_193 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 9 265 = true := bf_bo_193_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_194_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 17 283 = true) := ⟨by decide +kernel⟩
theorem bf_bo_194 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 17 283 = true := bf_bo_194_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_195_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 21 317 = true) := ⟨by decide +kernel⟩
theorem bf_bo_195 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 21 317 = true := bf_bo_195_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_196_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 25 359 = true) := ⟨by decide +kernel⟩
theorem bf_bo_196 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 25 359 = true := bf_bo_196_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_197_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 27 409 = true) := ⟨by decide +kernel⟩
theorem bf_bo_197 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 27 409 = true := bf_bo_197_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_198_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 50 463 = true) := ⟨by decide +kernel⟩
theorem bf_bo_198 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 50 463 = true := bf_bo_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_199_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 145 563 = true) := ⟨by decide +kernel⟩
theorem bf_bo_199 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 145 563 = true := bf_bo_199_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_200_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 9 853 = true) := ⟨by decide +kernel⟩
theorem bf_bo_200 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 9 853 = true := bf_bo_200_pl.down
theorem bf_bc_201 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 26 265 = true := testOdd_split_eq (by decide) (by decide) bf_bo_193 bf_bo_194
theorem bf_bc_202 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 47 265 = true := testOdd_split_eq (by decide) (by decide) bf_bc_201 bf_bo_195
theorem bf_bc_203 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 72 265 = true := testOdd_split_eq (by decide) (by decide) bf_bc_202 bf_bo_196
theorem bf_bc_204 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 99 265 = true := testOdd_split_eq (by decide) (by decide) bf_bc_203 bf_bo_197
theorem bf_bc_205 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 149 265 = true := testOdd_split_eq (by decide) (by decide) bf_bc_204 bf_bo_198
theorem bf_bc_206 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 294 265 = true := testOdd_split_eq (by decide) (by decide) bf_bc_205 bf_bo_199
theorem bf_bc_207 : testOdd (bootFracStep 36 17 47000000000 7 5 82845 164736) 303 265 = true := testOdd_split_eq (by decide) (by decide) bf_bc_206 bf_bo_200
theorem pl_eb_192 : bootFrac 36 17 47000000000 7 6 265 82845 164736 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_207
theorem pl_h1_191 : (Nat.ble 47000000000 82845 || (bootFrac 36 17 47000000000 7 6 (263+2)) 82845 164736) = true := or_right_true pl_eb_192
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_208_pl : PLift (powLoop 263 47000000000 (bootFrac 36 17 47000000000 7 6 (263+2)) 29 82845 164736 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_208 : powLoop 263 47000000000 (bootFrac 36 17 47000000000 7 6 (263+2)) 29 82845 164736 624 = true := pl_h2_208_pl.down
theorem cert_boot_t263 : powLoop 263 47000000000 (bootFrac 36 17 47000000000 7 6 (263+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_191 pl_h2_208
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_211_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 18 271 = true) := ⟨by decide +kernel⟩
theorem bf_bo_211 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 18 271 = true := bf_bo_211_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_212_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 20 307 = true) := ⟨by decide +kernel⟩
theorem bf_bo_212 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 20 307 = true := bf_bo_212_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_213_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 18 347 = true) := ⟨by decide +kernel⟩
theorem bf_bo_213 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 18 347 = true := bf_bo_213_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_214_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 28 383 = true) := ⟨by decide +kernel⟩
theorem bf_bo_214 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 28 383 = true := bf_bo_214_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_215_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 35 439 = true) := ⟨by decide +kernel⟩
theorem bf_bo_215 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 35 439 = true := bf_bo_215_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_216_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 65 509 = true) := ⟨by decide +kernel⟩
theorem bf_bo_216 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 65 509 = true := bf_bo_216_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_217_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 111 639 = true) := ⟨by decide +kernel⟩
theorem bf_bo_217 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 111 639 = true := bf_bo_217_pl.down
theorem bf_bc_218 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 38 271 = true := testOdd_split_eq (by decide) (by decide) bf_bo_211 bf_bo_212
theorem bf_bc_219 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 56 271 = true := testOdd_split_eq (by decide) (by decide) bf_bc_218 bf_bo_213
theorem bf_bc_220 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 84 271 = true := testOdd_split_eq (by decide) (by decide) bf_bc_219 bf_bo_214
theorem bf_bc_221 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 119 271 = true := testOdd_split_eq (by decide) (by decide) bf_bc_220 bf_bo_215
theorem bf_bc_222 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 184 271 = true := testOdd_split_eq (by decide) (by decide) bf_bc_221 bf_bo_216
theorem bf_bc_223 : testOdd (bootFracStep 36 17 47000000000 7 5 84735 168480) 295 271 = true := testOdd_split_eq (by decide) (by decide) bf_bc_222 bf_bo_217
theorem pl_eb_210 : bootFrac 36 17 47000000000 7 6 271 84735 168480 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_223
theorem pl_h1_209 : (Nat.ble 47000000000 84735 || (bootFrac 36 17 47000000000 7 6 (269+2)) 84735 168480) = true := or_right_true pl_eb_210
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_224_pl : PLift (powLoop 269 47000000000 (bootFrac 36 17 47000000000 7 6 (269+2)) 29 84735 168480 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_224 : powLoop 269 47000000000 (bootFrac 36 17 47000000000 7 6 (269+2)) 29 84735 168480 624 = true := pl_h2_224_pl.down
theorem cert_boot_t269 : powLoop 269 47000000000 (bootFrac 36 17 47000000000 7 6 (269+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_209 pl_h2_224
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_227_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 19 273 = true) := ⟨by decide +kernel⟩
theorem bf_bo_227 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 19 273 = true := bf_bo_227_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_228_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 19 311 = true) := ⟨by decide +kernel⟩
theorem bf_bo_228 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 19 311 = true := bf_bo_228_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_229_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 24 349 = true) := ⟨by decide +kernel⟩
theorem bf_bo_229 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 24 349 = true := bf_bo_229_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_230_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 30 397 = true) := ⟨by decide +kernel⟩
theorem bf_bo_230 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 30 397 = true := bf_bo_230_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_231_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 45 457 = true) := ⟨by decide +kernel⟩
theorem bf_bo_231 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 45 457 = true := bf_bo_231_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_232_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 117 547 = true) := ⟨by decide +kernel⟩
theorem bf_bo_232 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 117 547 = true := bf_bo_232_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_233_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 37 781 = true) := ⟨by decide +kernel⟩
theorem bf_bo_233 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 37 781 = true := bf_bo_233_pl.down
theorem bf_bc_234 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 38 273 = true := testOdd_split_eq (by decide) (by decide) bf_bo_227 bf_bo_228
theorem bf_bc_235 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 62 273 = true := testOdd_split_eq (by decide) (by decide) bf_bc_234 bf_bo_229
theorem bf_bc_236 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 92 273 = true := testOdd_split_eq (by decide) (by decide) bf_bc_235 bf_bo_230
theorem bf_bc_237 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 137 273 = true := testOdd_split_eq (by decide) (by decide) bf_bc_236 bf_bo_231
theorem bf_bc_238 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 254 273 = true := testOdd_split_eq (by decide) (by decide) bf_bc_237 bf_bo_232
theorem bf_bc_239 : testOdd (bootFracStep 36 17 47000000000 7 5 85365 169728) 291 273 = true := testOdd_split_eq (by decide) (by decide) bf_bc_238 bf_bo_233
theorem pl_eb_226 : bootFrac 36 17 47000000000 7 6 273 85365 169728 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_239
theorem pl_h1_225 : (Nat.ble 47000000000 85365 || (bootFrac 36 17 47000000000 7 6 (271+2)) 85365 169728) = true := or_right_true pl_eb_226
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_240_pl : PLift (powLoop 271 47000000000 (bootFrac 36 17 47000000000 7 6 (271+2)) 29 85365 169728 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_240 : powLoop 271 47000000000 (bootFrac 36 17 47000000000 7 6 (271+2)) 29 85365 169728 624 = true := pl_h2_240_pl.down
theorem cert_boot_t271 : powLoop 271 47000000000 (bootFrac 36 17 47000000000 7 6 (271+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_225 pl_h2_240
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_243_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 19 279 = true) := ⟨by decide +kernel⟩
theorem bf_bo_243 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 19 279 = true := bf_bo_243_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_244_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 25 317 = true) := ⟨by decide +kernel⟩
theorem bf_bo_244 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 25 317 = true := bf_bo_244_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_245_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 27 367 = true) := ⟨by decide +kernel⟩
theorem bf_bo_245 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 27 367 = true := bf_bo_245_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_246_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 33 421 = true) := ⟨by decide +kernel⟩
theorem bf_bo_246 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 33 421 = true := bf_bo_246_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_247_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 57 487 = true) := ⟨by decide +kernel⟩
theorem bf_bo_247 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 57 487 = true := bf_bo_247_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_248_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 122 601 = true) := ⟨by decide +kernel⟩
theorem bf_bo_248 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 122 601 = true := bf_bo_248_pl.down
theorem bf_bc_249 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 44 279 = true := testOdd_split_eq (by decide) (by decide) bf_bo_243 bf_bo_244
theorem bf_bc_250 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 71 279 = true := testOdd_split_eq (by decide) (by decide) bf_bc_249 bf_bo_245
theorem bf_bc_251 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 104 279 = true := testOdd_split_eq (by decide) (by decide) bf_bc_250 bf_bo_246
theorem bf_bc_252 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 161 279 = true := testOdd_split_eq (by decide) (by decide) bf_bc_251 bf_bo_247
theorem bf_bc_253 : testOdd (bootFracStep 36 17 47000000000 7 5 87255 173472) 283 279 = true := testOdd_split_eq (by decide) (by decide) bf_bc_252 bf_bo_248
theorem pl_eb_242 : bootFrac 36 17 47000000000 7 6 279 87255 173472 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_253
theorem pl_h1_241 : (Nat.ble 47000000000 87255 || (bootFrac 36 17 47000000000 7 6 (277+2)) 87255 173472) = true := or_right_true pl_eb_242
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_254_pl : PLift (powLoop 277 47000000000 (bootFrac 36 17 47000000000 7 6 (277+2)) 29 87255 173472 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_254 : powLoop 277 47000000000 (bootFrac 36 17 47000000000 7 6 (277+2)) 29 87255 173472 624 = true := pl_h2_254_pl.down
theorem cert_boot_t277 : powLoop 277 47000000000 (bootFrac 36 17 47000000000 7 6 (277+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_241 pl_h2_254
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_257_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 24 283 = true) := ⟨by decide +kernel⟩
theorem bf_bo_257 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 24 283 = true := bf_bo_257_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_258_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 24 331 = true) := ⟨by decide +kernel⟩
theorem bf_bo_258 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 24 331 = true := bf_bo_258_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_259_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 30 379 = true) := ⟨by decide +kernel⟩
theorem bf_bo_259 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 30 379 = true := bf_bo_259_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_260_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 41 439 = true) := ⟨by decide +kernel⟩
theorem bf_bo_260 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 41 439 = true := bf_bo_260_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_261_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 78 521 = true) := ⟨by decide +kernel⟩
theorem bf_bo_261 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 78 521 = true := bf_bo_261_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_262_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 79 677 = true) := ⟨by decide +kernel⟩
theorem bf_bo_262 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 79 677 = true := bf_bo_262_pl.down
theorem bf_bc_263 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 48 283 = true := testOdd_split_eq (by decide) (by decide) bf_bo_257 bf_bo_258
theorem bf_bc_264 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 78 283 = true := testOdd_split_eq (by decide) (by decide) bf_bc_263 bf_bo_259
theorem bf_bc_265 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 119 283 = true := testOdd_split_eq (by decide) (by decide) bf_bc_264 bf_bo_260
theorem bf_bc_266 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 197 283 = true := testOdd_split_eq (by decide) (by decide) bf_bc_265 bf_bo_261
theorem bf_bc_267 : testOdd (bootFracStep 36 17 47000000000 7 5 88515 175968) 276 283 = true := testOdd_split_eq (by decide) (by decide) bf_bc_266 bf_bo_262
theorem pl_eb_256 : bootFrac 36 17 47000000000 7 6 283 88515 175968 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_267
theorem pl_h1_255 : (Nat.ble 47000000000 88515 || (bootFrac 36 17 47000000000 7 6 (281+2)) 88515 175968) = true := or_right_true pl_eb_256
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_268_pl : PLift (powLoop 281 47000000000 (bootFrac 36 17 47000000000 7 6 (281+2)) 29 88515 175968 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_268 : powLoop 281 47000000000 (bootFrac 36 17 47000000000 7 6 (281+2)) 29 88515 175968 624 = true := pl_h2_268_pl.down
theorem cert_boot_t281 : powLoop 281 47000000000 (bootFrac 36 17 47000000000 7 6 (281+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_255 pl_h2_268
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_271_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 26 285 = true) := ⟨by decide +kernel⟩
theorem bf_bo_271 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 26 285 = true := bf_bo_271_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_272_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 23 337 = true) := ⟨by decide +kernel⟩
theorem bf_bo_272 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 23 337 = true := bf_bo_272_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_273_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 30 383 = true) := ⟨by decide +kernel⟩
theorem bf_bo_273 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 30 383 = true := bf_bo_273_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_274_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 40 443 = true) := ⟨by decide +kernel⟩
theorem bf_bo_274 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 40 443 = true := bf_bo_274_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_275_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 156 523 = true) := ⟨by decide +kernel⟩
theorem bf_bo_275 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 156 523 = true := bf_bo_275_pl.down
theorem bf_bc_276 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 49 285 = true := testOdd_split_eq (by decide) (by decide) bf_bo_271 bf_bo_272
theorem bf_bc_277 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 79 285 = true := testOdd_split_eq (by decide) (by decide) bf_bc_276 bf_bo_273
theorem bf_bc_278 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 119 285 = true := testOdd_split_eq (by decide) (by decide) bf_bc_277 bf_bo_274
theorem bf_bc_279 : testOdd (bootFracStep 36 17 47000000000 7 5 89145 177216) 275 285 = true := testOdd_split_eq (by decide) (by decide) bf_bc_278 bf_bo_275
theorem pl_eb_270 : bootFrac 36 17 47000000000 7 6 285 89145 177216 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_279
theorem pl_h1_269 : (Nat.ble 47000000000 89145 || (bootFrac 36 17 47000000000 7 6 (283+2)) 89145 177216) = true := or_right_true pl_eb_270
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_280_pl : PLift (powLoop 283 47000000000 (bootFrac 36 17 47000000000 7 6 (283+2)) 29 89145 177216 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_280 : powLoop 283 47000000000 (bootFrac 36 17 47000000000 7 6 (283+2)) 29 89145 177216 624 = true := pl_h2_280_pl.down
theorem cert_boot_t283 : powLoop 283 47000000000 (bootFrac 36 17 47000000000 7 6 (283+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_269 pl_h2_280
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_283_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 27 295 = true) := ⟨by decide +kernel⟩
theorem bf_bo_283 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 27 295 = true := bf_bo_283_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_284_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 26 349 = true) := ⟨by decide +kernel⟩
theorem bf_bo_284 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 26 349 = true := bf_bo_284_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_285_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 33 401 = true) := ⟨by decide +kernel⟩
theorem bf_bo_285 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 33 401 = true := bf_bo_285_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_286_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 63 467 = true) := ⟨by decide +kernel⟩
theorem bf_bo_286 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 63 467 = true := bf_bo_286_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_287_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 111 593 = true) := ⟨by decide +kernel⟩
theorem bf_bo_287 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 111 593 = true := bf_bo_287_pl.down
theorem bf_bc_288 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 53 295 = true := testOdd_split_eq (by decide) (by decide) bf_bo_283 bf_bo_284
theorem bf_bc_289 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 86 295 = true := testOdd_split_eq (by decide) (by decide) bf_bc_288 bf_bo_285
theorem bf_bc_290 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 149 295 = true := testOdd_split_eq (by decide) (by decide) bf_bc_289 bf_bo_286
theorem bf_bc_291 : testOdd (bootFracStep 36 17 47000000000 7 5 92295 183456) 260 295 = true := testOdd_split_eq (by decide) (by decide) bf_bc_290 bf_bo_287
theorem pl_eb_282 : bootFrac 36 17 47000000000 7 6 295 92295 183456 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_291
theorem pl_h1_281 : (Nat.ble 47000000000 92295 || (bootFrac 36 17 47000000000 7 6 (293+2)) 92295 183456) = true := or_right_true pl_eb_282
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_292_pl : PLift (powLoop 293 47000000000 (bootFrac 36 17 47000000000 7 6 (293+2)) 29 92295 183456 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_292 : powLoop 293 47000000000 (bootFrac 36 17 47000000000 7 6 (293+2)) 29 92295 183456 624 = true := pl_h2_292_pl.down
theorem cert_boot_t293 : powLoop 293 47000000000 (bootFrac 36 17 47000000000 7 6 (293+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_281 pl_h2_292
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_295_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 25 309 = true) := ⟨by decide +kernel⟩
theorem bf_bo_295 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 25 309 = true := bf_bo_295_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_296_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 31 359 = true) := ⟨by decide +kernel⟩
theorem bf_bo_296 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 31 359 = true := bf_bo_296_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_297_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 41 421 = true) := ⟨by decide +kernel⟩
theorem bf_bo_297 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 41 421 = true := bf_bo_297_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_298_pl : PLift (testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 146 503 = true) := ⟨by decide +kernel⟩
theorem bf_bo_298 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 146 503 = true := bf_bo_298_pl.down
theorem bf_bc_299 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 56 309 = true := testOdd_split_eq (by decide) (by decide) bf_bo_295 bf_bo_296
theorem bf_bc_300 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 97 309 = true := testOdd_split_eq (by decide) (by decide) bf_bc_299 bf_bo_297
theorem bf_bc_301 : testOdd (bootFracStep 36 17 47000000000 7 5 96705 192192) 243 309 = true := testOdd_split_eq (by decide) (by decide) bf_bc_300 bf_bo_298
theorem pl_eb_294 : bootFrac 36 17 47000000000 7 6 309 96705 192192 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_301
theorem pl_h1_293 : (Nat.ble 47000000000 96705 || (bootFrac 36 17 47000000000 7 6 (307+2)) 96705 192192) = true := or_right_true pl_eb_294
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_302_pl : PLift (powLoop 307 47000000000 (bootFrac 36 17 47000000000 7 6 (307+2)) 29 96705 192192 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_302 : powLoop 307 47000000000 (bootFrac 36 17 47000000000 7 6 (307+2)) 29 96705 192192 624 = true := pl_h2_302_pl.down
theorem cert_boot_t307 : powLoop 307 47000000000 (bootFrac 36 17 47000000000 7 6 (307+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_293 pl_h2_302

private theorem prime_t223 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (223 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 223 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 223 ^ e * number xs) < 624 * powerSum 223 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 223 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 223 e * divisorSum xs - 2 * (315 * 223 ^ e * number xs)) ≤ 315 * 223 ^ e * number xs)
    (hE12 : (624 * powerSum 223 e * divisorSum xs - 2 * (315 * 223 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 223 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 223 e * divisorSum xs - 2 * (315 * 223 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t223

private theorem prime_t227 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (227 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 227 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 227 ^ e * number xs) < 624 * powerSum 227 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 227 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 227 e * divisorSum xs - 2 * (315 * 227 ^ e * number xs)) ≤ 315 * 227 ^ e * number xs)
    (hE12 : (624 * powerSum 227 e * divisorSum xs - 2 * (315 * 227 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 227 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 227 e * divisorSum xs - 2 * (315 * 227 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t227

private theorem prime_t229 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (229 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 229 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 229 ^ e * number xs) < 624 * powerSum 229 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 229 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 229 e * divisorSum xs - 2 * (315 * 229 ^ e * number xs)) ≤ 315 * 229 ^ e * number xs)
    (hE12 : (624 * powerSum 229 e * divisorSum xs - 2 * (315 * 229 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 229 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 229 e * divisorSum xs - 2 * (315 * 229 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t229

private theorem prime_t233 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (233 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 233 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 233 ^ e * number xs) < 624 * powerSum 233 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 233 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 233 e * divisorSum xs - 2 * (315 * 233 ^ e * number xs)) ≤ 315 * 233 ^ e * number xs)
    (hE12 : (624 * powerSum 233 e * divisorSum xs - 2 * (315 * 233 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 233 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 233 e * divisorSum xs - 2 * (315 * 233 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t233

private theorem prime_t239 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (239 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 239 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 239 ^ e * number xs) < 624 * powerSum 239 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 239 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 239 e * divisorSum xs - 2 * (315 * 239 ^ e * number xs)) ≤ 315 * 239 ^ e * number xs)
    (hE12 : (624 * powerSum 239 e * divisorSum xs - 2 * (315 * 239 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 239 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 239 e * divisorSum xs - 2 * (315 * 239 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t239

private theorem prime_t241 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (241 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 241 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 241 ^ e * number xs) < 624 * powerSum 241 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 241 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 241 e * divisorSum xs - 2 * (315 * 241 ^ e * number xs)) ≤ 315 * 241 ^ e * number xs)
    (hE12 : (624 * powerSum 241 e * divisorSum xs - 2 * (315 * 241 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 241 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 241 e * divisorSum xs - 2 * (315 * 241 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t241

private theorem prime_t251 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (251 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 251 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 251 ^ e * number xs) < 624 * powerSum 251 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 251 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 251 e * divisorSum xs - 2 * (315 * 251 ^ e * number xs)) ≤ 315 * 251 ^ e * number xs)
    (hE12 : (624 * powerSum 251 e * divisorSum xs - 2 * (315 * 251 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 251 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 251 e * divisorSum xs - 2 * (315 * 251 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t251

private theorem prime_t257 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (257 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 257 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 257 ^ e * number xs) < 624 * powerSum 257 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 257 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 257 e * divisorSum xs - 2 * (315 * 257 ^ e * number xs)) ≤ 315 * 257 ^ e * number xs)
    (hE12 : (624 * powerSum 257 e * divisorSum xs - 2 * (315 * 257 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 257 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 257 e * divisorSum xs - 2 * (315 * 257 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t257

private theorem prime_t263 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (263 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 263 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 263 ^ e * number xs) < 624 * powerSum 263 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 263 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 263 e * divisorSum xs - 2 * (315 * 263 ^ e * number xs)) ≤ 315 * 263 ^ e * number xs)
    (hE12 : (624 * powerSum 263 e * divisorSum xs - 2 * (315 * 263 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 263 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 263 e * divisorSum xs - 2 * (315 * 263 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t263

private theorem prime_t269 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (269 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 269 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 269 ^ e * number xs) < 624 * powerSum 269 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 269 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 269 e * divisorSum xs - 2 * (315 * 269 ^ e * number xs)) ≤ 315 * 269 ^ e * number xs)
    (hE12 : (624 * powerSum 269 e * divisorSum xs - 2 * (315 * 269 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 269 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 269 e * divisorSum xs - 2 * (315 * 269 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t269

private theorem prime_t271 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (271 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 271 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 271 ^ e * number xs) < 624 * powerSum 271 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 271 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 271 e * divisorSum xs - 2 * (315 * 271 ^ e * number xs)) ≤ 315 * 271 ^ e * number xs)
    (hE12 : (624 * powerSum 271 e * divisorSum xs - 2 * (315 * 271 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 271 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 271 e * divisorSum xs - 2 * (315 * 271 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t271

private theorem prime_t277 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (277 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 277 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 277 ^ e * number xs) < 624 * powerSum 277 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 277 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 277 e * divisorSum xs - 2 * (315 * 277 ^ e * number xs)) ≤ 315 * 277 ^ e * number xs)
    (hE12 : (624 * powerSum 277 e * divisorSum xs - 2 * (315 * 277 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 277 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 277 e * divisorSum xs - 2 * (315 * 277 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t277

private theorem prime_t281 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (281 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 281 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 281 ^ e * number xs) < 624 * powerSum 281 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 281 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 281 e * divisorSum xs - 2 * (315 * 281 ^ e * number xs)) ≤ 315 * 281 ^ e * number xs)
    (hE12 : (624 * powerSum 281 e * divisorSum xs - 2 * (315 * 281 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 281 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 281 e * divisorSum xs - 2 * (315 * 281 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t281

private theorem prime_t283 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (283 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 283 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 283 ^ e * number xs) < 624 * powerSum 283 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 283 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 283 e * divisorSum xs - 2 * (315 * 283 ^ e * number xs)) ≤ 315 * 283 ^ e * number xs)
    (hE12 : (624 * powerSum 283 e * divisorSum xs - 2 * (315 * 283 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 283 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 283 e * divisorSum xs - 2 * (315 * 283 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t283

private theorem prime_t293 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (293 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 293 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 293 ^ e * number xs) < 624 * powerSum 293 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 293 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 293 e * divisorSum xs - 2 * (315 * 293 ^ e * number xs)) ≤ 315 * 293 ^ e * number xs)
    (hE12 : (624 * powerSum 293 e * divisorSum xs - 2 * (315 * 293 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 293 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 293 e * divisorSum xs - 2 * (315 * 293 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t293

private theorem prime_t307 (e : ℕ) (xs : Coordinates) (he : 1 ≤ e)
    (fit : TailFits (307 + 2) xs) (lu : xs.length ≤ 7)
    (hnlt : 315 * 307 ^ e * number xs < 10^21)
    (hab : 2 * (315 * 307 ^ e * number xs) < 624 * powerSum 307 e * divisorSum xs)
    (hprim : ∀ d ∈ (315 * 307 ^ e * number xs).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 307 e * divisorSum xs - 2 * (315 * 307 ^ e * number xs)) ≤ 315 * 307 ^ e * number xs)
    (hE12 : (624 * powerSum 307 e * divisorSum xs - 2 * (315 * 307 ^ e * number xs)) % 12 = 6) :
    ∃ T ⊆ (315 * 307 ^ e * number xs).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 307 e * divisorSum xs - 2 * (315 * 307 ^ e * number xs) :=
  solve_Lo_prime (by norm_num) (by decide) (by decide) he fit lu hnlt hab hprim h4E hE12 cert_boot_t307

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (h7b : 7 ∣ b) (hgt : ∀ p ∈ b.primeFactors, 7 < p → 211 < p) (hex : ∃ p ∈ b.primeFactors, 7 < p ∧ p ≤ 307)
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

  have hlu_xs3 : xs3.length ≤ 7 := by
    by_contra! bad
    have h0 : 315 * pMin 107 9 ≤ b * q := by
      rw [ne]
      have hpm : pMin 107 9 ≤ number ((t, e) :: xs3) :=
        (pMin_mono_length (by decide : 1 ≤ 107) (by simp only [List.length_cons]; omega)).trans (pMin_le tail2)
      exact Nat.mul_le_mul_left 315 hpm
    exact (by decide +kernel : ¬ 315 * pMin 107 9 < 10^21) (h0.trans_lt bound)
  have hne_t : b * q = 315 * t ^ e * number xs3 := by rw [ne, number_cons]; dsimp only; ring
  have hsig_t : ∑ d ∈ (b * q).divisors, d = 624 * powerSum t e * divisorSum xs3 := by
    have hds : divisorSum ((t, e) :: xs3) = powerSum t e * divisorSum xs3 := rfl
    rw [sig, hds]; ring
  have hnlt_t : 315 * t ^ e * number xs3 < 10^21 := by rwa [← hne_t]
  have hab_t : 2 * (315 * t ^ e * number xs3) < 624 * powerSum t e * divisorSum xs3 := by rwa [← hne_t, ← hsig_t]
  have hprim_t : ∀ d ∈ (315 * t ^ e * number xs3).properDivisors, d.Deficient := by rwa [← hne_t]
  have h4E_t : 4 * (624 * powerSum t e * divisorSum xs3 - 2 * (315 * t ^ e * number xs3)) ≤ 315 * t ^ e * number xs3 := by
    rwa [← hne_t, ← hsig_t]
  have hE12_t : (624 * powerSum t e * divisorSum xs3 - 2 * (315 * t ^ e * number xs3)) % 12 = 6 := by
    rwa [← hne_t, ← hsig_t]
  rw [hsig_t, hne_t]
  have ht_gt : 211 < t := hgt t ht_mem_b (by omega)
  have ht_lo : 223 ≤ t := by
    have hchk : ∀ x < 223, 212 ≤ x → ¬ x.Prime := by decide +kernel
    by_contra! hlt; exact hchk t hlt (by omega) ht_pr
  have ht_hi : t ≤ 307 := by obtain ⟨p0, hp0, hp7, hp307⟩ := hex; exact (ht_min_b p0 hp0 hp7).trans hp307
  have ht_mem : t ∈ ([223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ) := by
    have hchk : ∀ x ≤ 307, 223 ≤ x → x.Prime → x ∈ ([223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ) := by decide +kernel
    exact hchk t ht_hi ht_lo ht_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
  rcases ht_mem with rfl | ht_m_0
  · exact prime_t223 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_0 with rfl | ht_m_1
  · exact prime_t227 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_1 with rfl | ht_m_2
  · exact prime_t229 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_2 with rfl | ht_m_3
  · exact prime_t233 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_3 with rfl | ht_m_4
  · exact prime_t239 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_4 with rfl | ht_m_5
  · exact prime_t241 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_5 with rfl | ht_m_6
  · exact prime_t251 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_6 with rfl | ht_m_7
  · exact prime_t257 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_7 with rfl | ht_m_8
  · exact prime_t263 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_8 with rfl | ht_m_9
  · exact prime_t269 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_9 with rfl | ht_m_10
  · exact prime_t271 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_10 with rfl | ht_m_11
  · exact prime_t277 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_11 with rfl | ht_m_12
  · exact prime_t281 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_12 with rfl | ht_m_13
  · exact prime_t283 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  rcases ht_m_13 with rfl | ht_m_14
  · exact prime_t293 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t
  · subst ht_m_14; exact prime_t307 e xs3 he_pos tail3 hlu_xs3 hnlt_t hab_t hprim_t h4E_t hE12_t

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro b q hv3 h5b hne5 h6 h7b hgt hex hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 h7b hgt hex hb hq largest bound odd abundant primitive three_n hgt4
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
