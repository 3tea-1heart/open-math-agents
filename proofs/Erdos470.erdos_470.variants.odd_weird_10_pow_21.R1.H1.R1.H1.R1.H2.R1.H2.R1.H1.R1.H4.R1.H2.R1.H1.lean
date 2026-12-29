import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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


def boot495 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 78000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 495 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 78000000000 m s (boot495 i (t+2)))

def bootStep495 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 78000000000 m s (boot495 i (t+2))

theorem boot495_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 495 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep495 i m s) count start = true) :
    boot495 (i + 1) b m s = true := by
  have hr : testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 78000000000 m s (boot495 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot495; rw [hpre, hr]; simp

def scanStep495 (t : ℕ) : Bool :=
  !(rough t) || powers t 78000000000 495 936 (boot495 8 (t+2))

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



def gaps495 : List ℕ := [2, 7, 22]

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
  ∀ p ∈ prs, bankOK32 ((L ++ D).take 14) base p

private instance (gaps : List ℕ) (base g k n last : ℕ) (L D prs : List ℕ) :
    Decidable (seedCheck32 gaps base g k n last L D prs) := by
  unfold seedCheck32; infer_instance

private theorem seed_to_cov {gaps : List ℕ} {base g k n last : ℕ} {L D prs : List ℕ}
    (h : seedCheck32 gaps base g k n last L D prs) :
    Covers32 gaps base.properDivisors n ∧ 2 * base ≤ 3 * n ∧ ∀ p ∈ prs, bankOK32 ((L ++ D).take 14) base p := by
  obtain ⟨gb, nod, ld, cov, gr, le, bk⟩ := h
  refine ⟨enlarge32 gb (fun d hd => by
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

private theorem large_reserve_495 {p B : ℕ} (sc : Scaled32 gaps495 B)
    (hp : p.Prime) (pl : 13 ≤ p) (size : 6 * p ≤ B) (nd : ¬ p ∣ B) : Reserve32 gaps495 B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hn4 : 4 * p ≤ n := by omega
  have hz4 : 4 * p < z := by omega
  have hy0 : 4 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  by_cases hy2 : z / p - 2 ∈ gaps495
  · have hy3_ng : z / p - 3 ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hy2 ⊢; omega
    have hs_ng : z % p + 3 * p ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 3 * p) (by omega) hs_ng
    exact ⟨3, by omega, hy3_ng, T, hT, hnd T hT, eT⟩
  · have hs_ng : z % p + 2 * p ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 2 * p) (by omega) hs_ng
    exact ⟨2, by omega, hy2, T, hT, hnd T hT, eT⟩

private def seed495_pl : PLift (seedCheck32 gaps495 495 22 99 418 45 [1, 3, 5, 9, 11, 15, 33, 45] [55, 99, 165] []) := ⟨by decide +kernel⟩

private theorem reserve_495_t {t : ℕ} (ht : t.Prime) (tlo : 19 ≤ t) (thi : t ≤ 151)
    (cov : Covers32 gaps495 (495 : ℕ).properDivisors 418) : Reserve32 gaps495 495 t := by
  intro z hz
  have h495_nd : ¬ t ∣ 495 := fun h => by
    have hdiv : t ∣ 9 ∨ t ∣ 5 ∨ t ∣ 11 := by
      rcases ht.dvd_mul.mp (show t ∣ 9 * (5 * 11) from h) with h1 | h2
      · exact Or.inl h1
      · rcases ht.dvd_mul.mp h2 with h3 | h4
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
    rcases hdiv with h1 | h2 | h3
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  have hnd : ∀ T ⊆ (495 : ℕ).properDivisors, ∀ d ∈ T, ¬ t ∣ d := fun T hT d hd htd =>
    h495_nd (htd.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  have hrm : z % t < t := Nat.mod_lt z ht.pos
  by_cases hbig : 23 ≤ t
  · have hy0 : 2 ≤ z / t := (Nat.le_div_iff_mul_le ht.pos).mpr (by omega)
    by_cases hy1 : z / t - 1 ∈ gaps495
    · by_cases hrem : z % t ∈ gaps495
      · have hy2_ng : z / t - 2 ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hy1 ⊢; omega
        have hs_ng : z % t + 2 * t ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
        have hrem_le : z % t ≤ 22 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hrem; omega
        obtain ⟨T, hT, eT⟩ := cov (z % t + 2 * t) (by omega) hs_ng
        exact ⟨2, by omega, hy2_ng, T, hT, hnd T hT, eT⟩
      · have hy0_ng : z / t - 0 ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hy1 ⊢; omega
        obtain ⟨T, hT, eT⟩ := cov (z % t + 0 * t) (by omega) (by simpa using hrem)
        exact ⟨0, by omega, hy0_ng, T, hT, hnd T hT, eT⟩
    · have hs_ng : z % t + 1 * t ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 1 * t) (by omega) hs_ng
      exact ⟨1, by omega, hy1, T, hT, hnd T hT, eT⟩
  · have hy0 : 4 ≤ z / t := (Nat.le_div_iff_mul_le ht.pos).mpr (by omega)
    by_cases hy2 : z / t - 2 ∈ gaps495
    · have hy3_ng : z / t - 3 ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hy2 ⊢; omega
      have hs_ng : z % t + 3 * t ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 3 * t) (by omega) hs_ng
      exact ⟨3, by omega, hy3_ng, T, hT, hnd T hT, eT⟩
    · have hs_ng : z % t + 2 * t ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 2 * t) (by omega) hs_ng
      exact ⟨2, by omega, hy2, T, hT, hnd T hT, eT⟩


theorem boot495_bound {b m s i : ℕ} (ok : boot495 i b m s = true) (df : s < 2 * m) (h : m < 78000000000) :
    495 ≤ m ∧ (s + 144 ≤ 2 * m ∨ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot495] at ok
  | succ i =>
    simp only [boot495, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot495_extend {b m s i t e : ℕ} (ok : boot495 i b m s = true) (df : s < 2 * m)
    (h : m < 78000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 78000000000) :
    boot495 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot495] at ok
  | succ i =>
    simp only [boot495, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 78000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width495 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 78000000000 → boot495 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 495 ≤ m ∧ 6 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 495 ≤ m := by
    by_cases h : m < 78000000000
    · exact (boot495_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 78000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 6 t1))
    nlinarith only [big, x, nlt]
  rcases (boot495_bound (ok h) df h).2 with bound | hceil
  · have d : 144 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 6 * t ≤ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 6 cup.le
    omega

theorem scale_tail_495 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps495 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 78000000000 ≤ m * 9 ^ i) (ok : m < 78000000000 → boot495 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps495 (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have tlow := bl.trans bt
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width495 ok df fit len nlt ab
    have bank := large_reserve_495 sc tp tlow w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 78000000000 ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 78000000000 → boot495 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot495_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_1_pl : PLift (testOdd (bootStep495 7 9405 18720) 95 21 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_1 : testOdd (bootStep495 7 9405 18720) 95 21 = true := c495_sub_5_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_6_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 213 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_6 : testOdd (bootStep495 6 1984455 3968640) 1200 213 = true := c495_sub_5_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_7_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 2613 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_7 : testOdd (bootStep495 6 1984455 3968640) 1200 2613 = true := c495_sub_5_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_8_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 5013 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_8 : testOdd (bootStep495 6 1984455 3968640) 1200 5013 = true := c495_sub_5_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_9_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 7413 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_9 : testOdd (bootStep495 6 1984455 3968640) 1200 7413 = true := c495_sub_5_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_10_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 9813 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_10 : testOdd (bootStep495 6 1984455 3968640) 1200 9813 = true := c495_sub_5_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_11_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 12213 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_11 : testOdd (bootStep495 6 1984455 3968640) 1200 12213 = true := c495_sub_5_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_12_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 14613 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_12 : testOdd (bootStep495 6 1984455 3968640) 1200 14613 = true := c495_sub_5_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_13_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 17013 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_13 : testOdd (bootStep495 6 1984455 3968640) 1200 17013 = true := c495_sub_5_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_14_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 19413 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_14 : testOdd (bootStep495 6 1984455 3968640) 1200 19413 = true := c495_sub_5_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_15_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 21813 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_15 : testOdd (bootStep495 6 1984455 3968640) 1200 21813 = true := c495_sub_5_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_16_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 24213 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_16 : testOdd (bootStep495 6 1984455 3968640) 1200 24213 = true := c495_sub_5_bo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_17_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 26613 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_17 : testOdd (bootStep495 6 1984455 3968640) 1200 26613 = true := c495_sub_5_bo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_18_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 29013 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_18 : testOdd (bootStep495 6 1984455 3968640) 1200 29013 = true := c495_sub_5_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_19_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 31413 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_19 : testOdd (bootStep495 6 1984455 3968640) 1200 31413 = true := c495_sub_5_bo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_20_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 33813 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_20 : testOdd (bootStep495 6 1984455 3968640) 1200 33813 = true := c495_sub_5_bo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_21_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 1200 36213 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_21 : testOdd (bootStep495 6 1984455 3968640) 1200 36213 = true := c495_sub_5_bo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_22_pl : PLift (testOdd (bootStep495 6 1984455 3968640) 347 38613 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_22 : testOdd (bootStep495 6 1984455 3968640) 347 38613 = true := c495_sub_5_bo_22_pl.down
theorem c495_sub_5_bc_23 : testOdd (bootStep495 6 1984455 3968640) 2400 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bo_6 c495_sub_5_bo_7
theorem c495_sub_5_bc_24 : testOdd (bootStep495 6 1984455 3968640) 3600 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_23 c495_sub_5_bo_8
theorem c495_sub_5_bc_25 : testOdd (bootStep495 6 1984455 3968640) 4800 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_24 c495_sub_5_bo_9
theorem c495_sub_5_bc_26 : testOdd (bootStep495 6 1984455 3968640) 6000 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_25 c495_sub_5_bo_10
theorem c495_sub_5_bc_27 : testOdd (bootStep495 6 1984455 3968640) 7200 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_26 c495_sub_5_bo_11
theorem c495_sub_5_bc_28 : testOdd (bootStep495 6 1984455 3968640) 8400 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_27 c495_sub_5_bo_12
theorem c495_sub_5_bc_29 : testOdd (bootStep495 6 1984455 3968640) 9600 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_28 c495_sub_5_bo_13
theorem c495_sub_5_bc_30 : testOdd (bootStep495 6 1984455 3968640) 10800 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_29 c495_sub_5_bo_14
theorem c495_sub_5_bc_31 : testOdd (bootStep495 6 1984455 3968640) 12000 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_30 c495_sub_5_bo_15
theorem c495_sub_5_bc_32 : testOdd (bootStep495 6 1984455 3968640) 13200 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_31 c495_sub_5_bo_16
theorem c495_sub_5_bc_33 : testOdd (bootStep495 6 1984455 3968640) 14400 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_32 c495_sub_5_bo_17
theorem c495_sub_5_bc_34 : testOdd (bootStep495 6 1984455 3968640) 15600 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_33 c495_sub_5_bo_18
theorem c495_sub_5_bc_35 : testOdd (bootStep495 6 1984455 3968640) 16800 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_34 c495_sub_5_bo_19
theorem c495_sub_5_bc_36 : testOdd (bootStep495 6 1984455 3968640) 18000 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_35 c495_sub_5_bo_20
theorem c495_sub_5_bc_37 : testOdd (bootStep495 6 1984455 3968640) 19200 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_36 c495_sub_5_bo_21
theorem c495_sub_5_bc_38 : testOdd (bootStep495 6 1984455 3968640) 19547 213 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_37 c495_sub_5_bo_22
theorem c495_sub_5_eb_5 : boot495 7 213 1984455 3968640 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_5_bc_38
theorem c495_sub_5_bh1_4 : (Nat.ble 78000000000 1984455 || (boot495 7 (211+2)) 1984455 3968640) = true := or_right_true c495_sub_5_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bh2_39_pl : PLift (powLoop 211 78000000000 (boot495 7 (211+2)) 29 1984455 3968640 18720 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bh2_39 : powLoop 211 78000000000 (boot495 7 (211+2)) 29 1984455 3968640 18720 = true := c495_sub_5_bh2_39_pl.down
theorem c495_sub_5_bp211_3 : powLoop 211 78000000000 (boot495 7 (211+2)) 30 9405 18720 18720 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_5_bh1_4 c495_sub_5_bh2_39
theorem c495_sub_5_bo_2 : testOdd (bootStep495 7 9405 18720) 1 211 = true := testOdd_one (or_right_true c495_sub_5_bp211_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_40_pl : PLift (testOdd (bootStep495 7 9405 18720) 8 213 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_40 : testOdd (bootStep495 7 9405 18720) 8 213 = true := c495_sub_5_bo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_41_pl : PLift (testOdd (bootStep495 7 9405 18720) 6 229 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_41 : testOdd (bootStep495 7 9405 18720) 6 229 = true := c495_sub_5_bo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_42_pl : PLift (testOdd (bootStep495 7 9405 18720) 11 241 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_42 : testOdd (bootStep495 7 9405 18720) 11 241 = true := c495_sub_5_bo_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_43_pl : PLift (testOdd (bootStep495 7 9405 18720) 9 263 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_43 : testOdd (bootStep495 7 9405 18720) 9 263 = true := c495_sub_5_bo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_44_pl : PLift (testOdd (bootStep495 7 9405 18720) 18 281 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_44 : testOdd (bootStep495 7 9405 18720) 18 281 = true := c495_sub_5_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_45_pl : PLift (testOdd (bootStep495 7 9405 18720) 28 317 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_45 : testOdd (bootStep495 7 9405 18720) 28 317 = true := c495_sub_5_bo_45_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_46_pl : PLift (testOdd (bootStep495 7 9405 18720) 33 373 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_46 : testOdd (bootStep495 7 9405 18720) 33 373 = true := c495_sub_5_bo_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_47_pl : PLift (testOdd (bootStep495 7 9405 18720) 47 439 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_47 : testOdd (bootStep495 7 9405 18720) 47 439 = true := c495_sub_5_bo_47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_48_pl : PLift (testOdd (bootStep495 7 9405 18720) 64 533 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_48 : testOdd (bootStep495 7 9405 18720) 64 533 = true := c495_sub_5_bo_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_49_pl : PLift (testOdd (bootStep495 7 9405 18720) 161 661 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_49 : testOdd (bootStep495 7 9405 18720) 161 661 = true := c495_sub_5_bo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_5_bo_50_pl : PLift (testOdd (bootStep495 7 9405 18720) 34 983 = true) := ⟨by decide +kernel⟩
theorem c495_sub_5_bo_50 : testOdd (bootStep495 7 9405 18720) 34 983 = true := c495_sub_5_bo_50_pl.down
theorem c495_sub_5_bc_51 : testOdd (bootStep495 7 9405 18720) 96 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bo_1 c495_sub_5_bo_2
theorem c495_sub_5_bc_52 : testOdd (bootStep495 7 9405 18720) 104 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_51 c495_sub_5_bo_40
theorem c495_sub_5_bc_53 : testOdd (bootStep495 7 9405 18720) 110 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_52 c495_sub_5_bo_41
theorem c495_sub_5_bc_54 : testOdd (bootStep495 7 9405 18720) 121 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_53 c495_sub_5_bo_42
theorem c495_sub_5_bc_55 : testOdd (bootStep495 7 9405 18720) 130 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_54 c495_sub_5_bo_43
theorem c495_sub_5_bc_56 : testOdd (bootStep495 7 9405 18720) 148 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_55 c495_sub_5_bo_44
theorem c495_sub_5_bc_57 : testOdd (bootStep495 7 9405 18720) 176 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_56 c495_sub_5_bo_45
theorem c495_sub_5_bc_58 : testOdd (bootStep495 7 9405 18720) 209 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_57 c495_sub_5_bo_46
theorem c495_sub_5_bc_59 : testOdd (bootStep495 7 9405 18720) 256 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_58 c495_sub_5_bo_47
theorem c495_sub_5_bc_60 : testOdd (bootStep495 7 9405 18720) 320 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_59 c495_sub_5_bo_48
theorem c495_sub_5_bc_61 : testOdd (bootStep495 7 9405 18720) 481 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_60 c495_sub_5_bo_49
theorem c495_sub_5_bc_62 : testOdd (bootStep495 7 9405 18720) 515 21 = true := testOdd_split_eq (by decide) (by decide) c495_sub_5_bc_61 c495_sub_5_bo_50
theorem c495_eb_4 : boot495 8 21 9405 18720 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_5_bc_62
theorem c495_h1_3 : (Nat.ble 78000000000 9405 || (boot495 8 (19+2)) 9405 18720) = true := or_right_true c495_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_6_pl : PLift (powLoop 19 78000000000 (boot495 8 (19+2)) 29 9405 18720 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_6 : powLoop 19 78000000000 (boot495 8 (19+2)) 29 9405 18720 936 = true := c495_h2_6_pl.down
theorem c495_p19_2 : powLoop 19 78000000000 (boot495 8 (19+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_3 c495_h2_6
theorem c495_o_1 : testOdd scanStep495 1 19 = true := testOdd_one (or_right_true c495_p19_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_7_pl : PLift (testOdd scanStep495 1 21 = true) := ⟨by decide +kernel⟩
theorem c495_o_7 : testOdd scanStep495 1 21 = true := c495_o_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_12_bo_1_pl : PLift (testOdd (bootStep495 7 11385 22464) 29 25 = true) := ⟨by decide +kernel⟩
theorem c495_sub_12_bo_1 : testOdd (bootStep495 7 11385 22464) 29 25 = true := c495_sub_12_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_12_bo_2_pl : PLift (testOdd (bootStep495 7 11385 22464) 12 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_12_bo_2 : testOdd (bootStep495 7 11385 22464) 12 83 = true := c495_sub_12_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_12_bo_3_pl : PLift (testOdd (bootStep495 7 11385 22464) 21 107 = true) := ⟨by decide +kernel⟩
theorem c495_sub_12_bo_3 : testOdd (bootStep495 7 11385 22464) 21 107 = true := c495_sub_12_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_12_bo_4_pl : PLift (testOdd (bootStep495 7 11385 22464) 60 149 = true) := ⟨by decide +kernel⟩
theorem c495_sub_12_bo_4 : testOdd (bootStep495 7 11385 22464) 60 149 = true := c495_sub_12_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_12_bo_5_pl : PLift (testOdd (bootStep495 7 11385 22464) 91 269 = true) := ⟨by decide +kernel⟩
theorem c495_sub_12_bo_5 : testOdd (bootStep495 7 11385 22464) 91 269 = true := c495_sub_12_bo_5_pl.down
theorem c495_sub_12_bc_6 : testOdd (bootStep495 7 11385 22464) 41 25 = true := testOdd_split_eq (by decide) (by decide) c495_sub_12_bo_1 c495_sub_12_bo_2
theorem c495_sub_12_bc_7 : testOdd (bootStep495 7 11385 22464) 62 25 = true := testOdd_split_eq (by decide) (by decide) c495_sub_12_bc_6 c495_sub_12_bo_3
theorem c495_sub_12_bc_8 : testOdd (bootStep495 7 11385 22464) 122 25 = true := testOdd_split_eq (by decide) (by decide) c495_sub_12_bc_7 c495_sub_12_bo_4
theorem c495_sub_12_bc_9 : testOdd (bootStep495 7 11385 22464) 213 25 = true := testOdd_split_eq (by decide) (by decide) c495_sub_12_bc_8 c495_sub_12_bo_5
theorem c495_eb_11 : boot495 8 25 11385 22464 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_12_bc_9
theorem c495_h1_10 : (Nat.ble 78000000000 11385 || (boot495 8 (23+2)) 11385 22464) = true := or_right_true c495_eb_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_16_bo_1_pl : PLift (testOdd (bootStep495 7 261855 517608) 42 25 = true) := ⟨by decide +kernel⟩
theorem c495_sub_16_bo_1 : testOdd (bootStep495 7 261855 517608) 42 25 = true := c495_sub_16_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_16_bo_2_pl : PLift (testOdd (bootStep495 7 261855 517608) 62 109 = true) := ⟨by decide +kernel⟩
theorem c495_sub_16_bo_2 : testOdd (bootStep495 7 261855 517608) 62 109 = true := c495_sub_16_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_16_bo_3_pl : PLift (testOdd (bootStep495 7 261855 517608) 99 233 = true) := ⟨by decide +kernel⟩
theorem c495_sub_16_bo_3 : testOdd (bootStep495 7 261855 517608) 99 233 = true := c495_sub_16_bo_3_pl.down
theorem c495_sub_16_bc_4 : testOdd (bootStep495 7 261855 517608) 104 25 = true := testOdd_split_eq (by decide) (by decide) c495_sub_16_bo_1 c495_sub_16_bo_2
theorem c495_sub_16_bc_5 : testOdd (bootStep495 7 261855 517608) 203 25 = true := testOdd_split_eq (by decide) (by decide) c495_sub_16_bc_4 c495_sub_16_bo_3
theorem c495_eb_15 : boot495 8 25 261855 517608 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_16_bc_5
theorem c495_h1_14 : (Nat.ble 78000000000 261855 || (boot495 8 (23+2)) 261855 517608) = true := or_right_true c495_eb_15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_17_pl : PLift (powLoop 23 78000000000 (boot495 8 (23+2)) 28 261855 517608 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_17 : powLoop 23 78000000000 (boot495 8 (23+2)) 28 261855 517608 936 = true := c495_h2_17_pl.down
theorem c495_h2_13 : powLoop 23 78000000000 (boot495 8 (23+2)) 29 11385 22464 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_14 c495_h2_17
theorem c495_p23_9 : powLoop 23 78000000000 (boot495 8 (23+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_10 c495_h2_13
theorem c495_o_8 : testOdd scanStep495 1 23 = true := testOdd_one (or_right_true c495_p23_9)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_18_pl : PLift (testOdd scanStep495 2 25 = true) := ⟨by decide +kernel⟩
theorem c495_o_18 : testOdd scanStep495 2 25 = true := c495_o_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_1_pl : PLift (testOdd (bootStep495 7 14355 28080) 14 31 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_1 : testOdd (bootStep495 7 14355 28080) 14 31 = true := c495_sub_23_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_2_pl : PLift (testOdd (bootStep495 7 14355 28080) 4 59 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_2 : testOdd (bootStep495 7 14355 28080) 4 59 = true := c495_sub_23_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_3_pl : PLift (testOdd (bootStep495 7 14355 28080) 2 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_3 : testOdd (bootStep495 7 14355 28080) 2 67 = true := c495_sub_23_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_4_pl : PLift (testOdd (bootStep495 7 14355 28080) 1 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_4 : testOdd (bootStep495 7 14355 28080) 1 71 = true := c495_sub_23_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_5_pl : PLift (testOdd (bootStep495 7 14355 28080) 2 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_5 : testOdd (bootStep495 7 14355 28080) 2 73 = true := c495_sub_23_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_6_pl : PLift (testOdd (bootStep495 7 14355 28080) 1 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_6 : testOdd (bootStep495 7 14355 28080) 1 77 = true := c495_sub_23_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_7_pl : PLift (testOdd (bootStep495 7 14355 28080) 2 79 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_7 : testOdd (bootStep495 7 14355 28080) 2 79 = true := c495_sub_23_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_8_pl : PLift (testOdd (bootStep495 7 14355 28080) 3 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_8 : testOdd (bootStep495 7 14355 28080) 3 83 = true := c495_sub_23_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_9_pl : PLift (testOdd (bootStep495 7 14355 28080) 1 89 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_9 : testOdd (bootStep495 7 14355 28080) 1 89 = true := c495_sub_23_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_10_pl : PLift (testOdd (bootStep495 7 14355 28080) 3 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_10 : testOdd (bootStep495 7 14355 28080) 3 91 = true := c495_sub_23_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_11_pl : PLift (testOdd (bootStep495 7 14355 28080) 3 97 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_11 : testOdd (bootStep495 7 14355 28080) 3 97 = true := c495_sub_23_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_12_pl : PLift (testOdd (bootStep495 7 14355 28080) 5 103 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_12 : testOdd (bootStep495 7 14355 28080) 5 103 = true := c495_sub_23_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_23_bo_13_pl : PLift (testOdd (bootStep495 7 14355 28080) 82 113 = true) := ⟨by decide +kernel⟩
theorem c495_sub_23_bo_13 : testOdd (bootStep495 7 14355 28080) 82 113 = true := c495_sub_23_bo_13_pl.down
theorem c495_sub_23_bc_14 : testOdd (bootStep495 7 14355 28080) 18 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bo_1 c495_sub_23_bo_2
theorem c495_sub_23_bc_15 : testOdd (bootStep495 7 14355 28080) 20 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_14 c495_sub_23_bo_3
theorem c495_sub_23_bc_16 : testOdd (bootStep495 7 14355 28080) 21 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_15 c495_sub_23_bo_4
theorem c495_sub_23_bc_17 : testOdd (bootStep495 7 14355 28080) 23 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_16 c495_sub_23_bo_5
theorem c495_sub_23_bc_18 : testOdd (bootStep495 7 14355 28080) 24 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_17 c495_sub_23_bo_6
theorem c495_sub_23_bc_19 : testOdd (bootStep495 7 14355 28080) 26 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_18 c495_sub_23_bo_7
theorem c495_sub_23_bc_20 : testOdd (bootStep495 7 14355 28080) 29 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_19 c495_sub_23_bo_8
theorem c495_sub_23_bc_21 : testOdd (bootStep495 7 14355 28080) 30 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_20 c495_sub_23_bo_9
theorem c495_sub_23_bc_22 : testOdd (bootStep495 7 14355 28080) 33 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_21 c495_sub_23_bo_10
theorem c495_sub_23_bc_23 : testOdd (bootStep495 7 14355 28080) 36 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_22 c495_sub_23_bo_11
theorem c495_sub_23_bc_24 : testOdd (bootStep495 7 14355 28080) 41 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_23 c495_sub_23_bo_12
theorem c495_sub_23_bc_25 : testOdd (bootStep495 7 14355 28080) 123 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_23_bc_24 c495_sub_23_bo_13
theorem c495_eb_22 : boot495 8 31 14355 28080 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_23_bc_25
theorem c495_h1_21 : (Nat.ble 78000000000 14355 || (boot495 8 (29+2)) 14355 28080) = true := or_right_true c495_eb_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_27_bo_1_pl : PLift (testOdd (bootStep495 7 416295 815256) 50 31 = true) := ⟨by decide +kernel⟩
theorem c495_sub_27_bo_1 : testOdd (bootStep495 7 416295 815256) 50 31 = true := c495_sub_27_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_27_bo_2_pl : PLift (testOdd (bootStep495 7 416295 815256) 82 131 = true) := ⟨by decide +kernel⟩
theorem c495_sub_27_bo_2 : testOdd (bootStep495 7 416295 815256) 82 131 = true := c495_sub_27_bo_2_pl.down
theorem c495_sub_27_bc_3 : testOdd (bootStep495 7 416295 815256) 132 31 = true := testOdd_split_eq (by decide) (by decide) c495_sub_27_bo_1 c495_sub_27_bo_2
theorem c495_eb_26 : boot495 8 31 416295 815256 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_27_bc_3
theorem c495_h1_25 : (Nat.ble 78000000000 416295 || (boot495 8 (29+2)) 416295 815256) = true := or_right_true c495_eb_26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_28_pl : PLift (powLoop 29 78000000000 (boot495 8 (29+2)) 28 416295 815256 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_28 : powLoop 29 78000000000 (boot495 8 (29+2)) 28 416295 815256 936 = true := c495_h2_28_pl.down
theorem c495_h2_24 : powLoop 29 78000000000 (boot495 8 (29+2)) 29 14355 28080 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_25 c495_h2_28
theorem c495_p29_20 : powLoop 29 78000000000 (boot495 8 (29+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_21 c495_h2_24
theorem c495_o_19 : testOdd scanStep495 1 29 = true := testOdd_one (or_right_true c495_p29_20)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_1_pl : PLift (testOdd (bootStep495 7 15345 29952) 5 33 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_1 : testOdd (bootStep495 7 15345 29952) 5 33 = true := c495_sub_33_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_2_pl : PLift (testOdd (bootStep495 7 15345 29952) 5 43 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_2 : testOdd (bootStep495 7 15345 29952) 5 43 = true := c495_sub_33_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_3_pl : PLift (testOdd (bootStep495 7 15345 29952) 3 53 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_3 : testOdd (bootStep495 7 15345 29952) 3 53 = true := c495_sub_33_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_4_pl : PLift (testOdd (bootStep495 7 15345 29952) 1 59 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_4 : testOdd (bootStep495 7 15345 29952) 1 59 = true := c495_sub_33_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_5_pl : PLift (testOdd (bootStep495 7 15345 29952) 3 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_5 : testOdd (bootStep495 7 15345 29952) 3 61 = true := c495_sub_33_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_6_pl : PLift (testOdd (bootStep495 7 15345 29952) 2 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_6 : testOdd (bootStep495 7 15345 29952) 2 67 = true := c495_sub_33_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_7_pl : PLift (testOdd (bootStep495 7 15345 29952) 1 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_7 : testOdd (bootStep495 7 15345 29952) 1 71 = true := c495_sub_33_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_8_pl : PLift (testOdd (bootStep495 7 15345 29952) 2 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_8 : testOdd (bootStep495 7 15345 29952) 2 73 = true := c495_sub_33_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_9_pl : PLift (testOdd (bootStep495 7 15345 29952) 1 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_9 : testOdd (bootStep495 7 15345 29952) 1 77 = true := c495_sub_33_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_10_pl : PLift (testOdd (bootStep495 7 15345 29952) 2 79 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_10 : testOdd (bootStep495 7 15345 29952) 2 79 = true := c495_sub_33_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_11_pl : PLift (testOdd (bootStep495 7 15345 29952) 3 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_11 : testOdd (bootStep495 7 15345 29952) 3 83 = true := c495_sub_33_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_12_pl : PLift (testOdd (bootStep495 7 15345 29952) 1 89 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_12 : testOdd (bootStep495 7 15345 29952) 1 89 = true := c495_sub_33_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_13_pl : PLift (testOdd (bootStep495 7 15345 29952) 5 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_13 : testOdd (bootStep495 7 15345 29952) 5 91 = true := c495_sub_33_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_14_pl : PLift (testOdd (bootStep495 7 15345 29952) 4 101 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_14 : testOdd (bootStep495 7 15345 29952) 4 101 = true := c495_sub_33_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_15_pl : PLift (testOdd (bootStep495 7 15345 29952) 59 109 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_15 : testOdd (bootStep495 7 15345 29952) 59 109 = true := c495_sub_33_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_33_bo_16_pl : PLift (testOdd (bootStep495 7 15345 29952) 34 227 = true) := ⟨by decide +kernel⟩
theorem c495_sub_33_bo_16 : testOdd (bootStep495 7 15345 29952) 34 227 = true := c495_sub_33_bo_16_pl.down
theorem c495_sub_33_bc_17 : testOdd (bootStep495 7 15345 29952) 10 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bo_1 c495_sub_33_bo_2
theorem c495_sub_33_bc_18 : testOdd (bootStep495 7 15345 29952) 13 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_17 c495_sub_33_bo_3
theorem c495_sub_33_bc_19 : testOdd (bootStep495 7 15345 29952) 14 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_18 c495_sub_33_bo_4
theorem c495_sub_33_bc_20 : testOdd (bootStep495 7 15345 29952) 17 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_19 c495_sub_33_bo_5
theorem c495_sub_33_bc_21 : testOdd (bootStep495 7 15345 29952) 19 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_20 c495_sub_33_bo_6
theorem c495_sub_33_bc_22 : testOdd (bootStep495 7 15345 29952) 20 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_21 c495_sub_33_bo_7
theorem c495_sub_33_bc_23 : testOdd (bootStep495 7 15345 29952) 22 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_22 c495_sub_33_bo_8
theorem c495_sub_33_bc_24 : testOdd (bootStep495 7 15345 29952) 23 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_23 c495_sub_33_bo_9
theorem c495_sub_33_bc_25 : testOdd (bootStep495 7 15345 29952) 25 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_24 c495_sub_33_bo_10
theorem c495_sub_33_bc_26 : testOdd (bootStep495 7 15345 29952) 28 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_25 c495_sub_33_bo_11
theorem c495_sub_33_bc_27 : testOdd (bootStep495 7 15345 29952) 29 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_26 c495_sub_33_bo_12
theorem c495_sub_33_bc_28 : testOdd (bootStep495 7 15345 29952) 34 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_27 c495_sub_33_bo_13
theorem c495_sub_33_bc_29 : testOdd (bootStep495 7 15345 29952) 38 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_28 c495_sub_33_bo_14
theorem c495_sub_33_bc_30 : testOdd (bootStep495 7 15345 29952) 97 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_29 c495_sub_33_bo_15
theorem c495_sub_33_bc_31 : testOdd (bootStep495 7 15345 29952) 131 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_33_bc_30 c495_sub_33_bo_16
theorem c495_eb_32 : boot495 8 33 15345 29952 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_33_bc_31
theorem c495_h1_31 : (Nat.ble 78000000000 15345 || (boot495 8 (31+2)) 15345 29952) = true := or_right_true c495_eb_32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_37_bo_1_pl : PLift (testOdd (bootStep495 7 475695 929448) 40 33 = true) := ⟨by decide +kernel⟩
theorem c495_sub_37_bo_1 : testOdd (bootStep495 7 475695 929448) 40 33 = true := c495_sub_37_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_37_bo_2_pl : PLift (testOdd (bootStep495 7 475695 929448) 76 113 = true) := ⟨by decide +kernel⟩
theorem c495_sub_37_bo_2 : testOdd (bootStep495 7 475695 929448) 76 113 = true := c495_sub_37_bo_2_pl.down
theorem c495_sub_37_bc_3 : testOdd (bootStep495 7 475695 929448) 116 33 = true := testOdd_split_eq (by decide) (by decide) c495_sub_37_bo_1 c495_sub_37_bo_2
theorem c495_eb_36 : boot495 8 33 475695 929448 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_37_bc_3
theorem c495_h1_35 : (Nat.ble 78000000000 475695 || (boot495 8 (31+2)) 475695 929448) = true := or_right_true c495_eb_36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_38_pl : PLift (powLoop 31 78000000000 (boot495 8 (31+2)) 28 475695 929448 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_38 : powLoop 31 78000000000 (boot495 8 (31+2)) 28 475695 929448 936 = true := c495_h2_38_pl.down
theorem c495_h2_34 : powLoop 31 78000000000 (boot495 8 (31+2)) 29 15345 29952 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_35 c495_h2_38
theorem c495_p31_30 : powLoop 31 78000000000 (boot495 8 (31+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_31 c495_h2_34
theorem c495_o_29 : testOdd scanStep495 1 31 = true := testOdd_one (or_right_true c495_p31_30)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_39_pl : PLift (testOdd scanStep495 2 33 = true) := ⟨by decide +kernel⟩
theorem c495_o_39 : testOdd scanStep495 2 33 = true := c495_o_39_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_1_pl : PLift (testOdd (bootStep495 7 18315 35568) 2 39 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_1 : testOdd (bootStep495 7 18315 35568) 2 39 = true := c495_sub_44_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_2_pl : PLift (testOdd (bootStep495 7 18315 35568) 2 43 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_2 : testOdd (bootStep495 7 18315 35568) 2 43 = true := c495_sub_44_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_3_pl : PLift (testOdd (bootStep495 7 18315 35568) 1 47 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_3 : testOdd (bootStep495 7 18315 35568) 1 47 = true := c495_sub_44_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_4_pl : PLift (testOdd (bootStep495 7 18315 35568) 2 49 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_4 : testOdd (bootStep495 7 18315 35568) 2 49 = true := c495_sub_44_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_5_pl : PLift (testOdd (bootStep495 7 18315 35568) 3 53 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_5 : testOdd (bootStep495 7 18315 35568) 3 53 = true := c495_sub_44_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_6_pl : PLift (testOdd (bootStep495 7 18315 35568) 1 59 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_6 : testOdd (bootStep495 7 18315 35568) 1 59 = true := c495_sub_44_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_7_pl : PLift (testOdd (bootStep495 7 18315 35568) 3 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_7 : testOdd (bootStep495 7 18315 35568) 3 61 = true := c495_sub_44_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_8_pl : PLift (testOdd (bootStep495 7 18315 35568) 2 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_8 : testOdd (bootStep495 7 18315 35568) 2 67 = true := c495_sub_44_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_9_pl : PLift (testOdd (bootStep495 7 18315 35568) 1 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_9 : testOdd (bootStep495 7 18315 35568) 1 71 = true := c495_sub_44_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_10_pl : PLift (testOdd (bootStep495 7 18315 35568) 2 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_10 : testOdd (bootStep495 7 18315 35568) 2 73 = true := c495_sub_44_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_11_pl : PLift (testOdd (bootStep495 7 18315 35568) 1 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_11 : testOdd (bootStep495 7 18315 35568) 1 77 = true := c495_sub_44_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_12_pl : PLift (testOdd (bootStep495 7 18315 35568) 2 79 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_12 : testOdd (bootStep495 7 18315 35568) 2 79 = true := c495_sub_44_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_13_pl : PLift (testOdd (bootStep495 7 18315 35568) 4 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_13 : testOdd (bootStep495 7 18315 35568) 4 83 = true := c495_sub_44_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_14_pl : PLift (testOdd (bootStep495 7 18315 35568) 6 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_14 : testOdd (bootStep495 7 18315 35568) 6 91 = true := c495_sub_44_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_15_pl : PLift (testOdd (bootStep495 7 18315 35568) 39 103 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_15 : testOdd (bootStep495 7 18315 35568) 39 103 = true := c495_sub_44_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_44_bo_16_pl : PLift (testOdd (bootStep495 7 18315 35568) 32 181 = true) := ⟨by decide +kernel⟩
theorem c495_sub_44_bo_16 : testOdd (bootStep495 7 18315 35568) 32 181 = true := c495_sub_44_bo_16_pl.down
theorem c495_sub_44_bc_17 : testOdd (bootStep495 7 18315 35568) 4 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bo_1 c495_sub_44_bo_2
theorem c495_sub_44_bc_18 : testOdd (bootStep495 7 18315 35568) 5 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_17 c495_sub_44_bo_3
theorem c495_sub_44_bc_19 : testOdd (bootStep495 7 18315 35568) 7 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_18 c495_sub_44_bo_4
theorem c495_sub_44_bc_20 : testOdd (bootStep495 7 18315 35568) 10 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_19 c495_sub_44_bo_5
theorem c495_sub_44_bc_21 : testOdd (bootStep495 7 18315 35568) 11 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_20 c495_sub_44_bo_6
theorem c495_sub_44_bc_22 : testOdd (bootStep495 7 18315 35568) 14 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_21 c495_sub_44_bo_7
theorem c495_sub_44_bc_23 : testOdd (bootStep495 7 18315 35568) 16 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_22 c495_sub_44_bo_8
theorem c495_sub_44_bc_24 : testOdd (bootStep495 7 18315 35568) 17 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_23 c495_sub_44_bo_9
theorem c495_sub_44_bc_25 : testOdd (bootStep495 7 18315 35568) 19 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_24 c495_sub_44_bo_10
theorem c495_sub_44_bc_26 : testOdd (bootStep495 7 18315 35568) 20 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_25 c495_sub_44_bo_11
theorem c495_sub_44_bc_27 : testOdd (bootStep495 7 18315 35568) 22 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_26 c495_sub_44_bo_12
theorem c495_sub_44_bc_28 : testOdd (bootStep495 7 18315 35568) 26 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_27 c495_sub_44_bo_13
theorem c495_sub_44_bc_29 : testOdd (bootStep495 7 18315 35568) 32 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_28 c495_sub_44_bo_14
theorem c495_sub_44_bc_30 : testOdd (bootStep495 7 18315 35568) 71 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_29 c495_sub_44_bo_15
theorem c495_sub_44_bc_31 : testOdd (bootStep495 7 18315 35568) 103 39 = true := testOdd_split_eq (by decide) (by decide) c495_sub_44_bc_30 c495_sub_44_bo_16
theorem c495_eb_43 : boot495 8 39 18315 35568 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_44_bc_31
theorem c495_h1_42 : (Nat.ble 78000000000 18315 || (boot495 8 (37+2)) 18315 35568) = true := or_right_true c495_eb_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_45_pl : PLift (powLoop 37 78000000000 (boot495 8 (37+2)) 29 18315 35568 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_45 : powLoop 37 78000000000 (boot495 8 (37+2)) 29 18315 35568 936 = true := c495_h2_45_pl.down
theorem c495_p37_41 : powLoop 37 78000000000 (boot495 8 (37+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_42 c495_h2_45
theorem c495_o_40 : testOdd scanStep495 1 37 = true := testOdd_one (or_right_true c495_p37_41)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_46_pl : PLift (testOdd scanStep495 1 39 = true) := ⟨by decide +kernel⟩
theorem c495_o_46 : testOdd scanStep495 1 39 = true := c495_o_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_1_pl : PLift (testOdd (bootStep495 7 20295 39312) 2 43 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_1 : testOdd (bootStep495 7 20295 39312) 2 43 = true := c495_sub_51_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_2_pl : PLift (testOdd (bootStep495 7 20295 39312) 1 47 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_2 : testOdd (bootStep495 7 20295 39312) 1 47 = true := c495_sub_51_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_3_pl : PLift (testOdd (bootStep495 7 20295 39312) 2 49 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_3 : testOdd (bootStep495 7 20295 39312) 2 49 = true := c495_sub_51_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bh1_6_pl : PLift ((Nat.ble 78000000000 1075635 || (boot495 7 (53+2)) 1075635 2122848) = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bh1_6 : (Nat.ble 78000000000 1075635 || (boot495 7 (53+2)) 1075635 2122848) = true := c495_sub_51_bh1_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bh2_7_pl : PLift (powLoop 53 78000000000 (boot495 7 (53+2)) 29 1075635 2122848 39312 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bh2_7 : powLoop 53 78000000000 (boot495 7 (53+2)) 29 1075635 2122848 39312 = true := c495_sub_51_bh2_7_pl.down
theorem c495_sub_51_bp53_5 : powLoop 53 78000000000 (boot495 7 (53+2)) 30 20295 39312 39312 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_51_bh1_6 c495_sub_51_bh2_7
theorem c495_sub_51_bo_4 : testOdd (bootStep495 7 20295 39312) 1 53 = true := testOdd_one (or_right_true c495_sub_51_bp53_5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_8_pl : PLift (testOdd (bootStep495 7 20295 39312) 2 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_8 : testOdd (bootStep495 7 20295 39312) 2 55 = true := c495_sub_51_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_13_pl : PLift (testOdd (bootStep495 6 1197405 2358720) 66 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_13 : testOdd (bootStep495 6 1197405 2358720) 66 61 = true := c495_sub_51_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_14_pl : PLift (testOdd (bootStep495 6 1197405 2358720) 71 193 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_14 : testOdd (bootStep495 6 1197405 2358720) 71 193 = true := c495_sub_51_bo_14_pl.down
theorem c495_sub_51_bc_15 : testOdd (bootStep495 6 1197405 2358720) 137 61 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bo_13 c495_sub_51_bo_14
theorem c495_sub_51_eb_12 : boot495 7 61 1197405 2358720 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_51_bc_15
theorem c495_sub_51_bh1_11 : (Nat.ble 78000000000 1197405 || (boot495 7 (59+2)) 1197405 2358720) = true := or_right_true c495_sub_51_eb_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bh2_16_pl : PLift (powLoop 59 78000000000 (boot495 7 (59+2)) 29 1197405 2358720 39312 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bh2_16 : powLoop 59 78000000000 (boot495 7 (59+2)) 29 1197405 2358720 39312 = true := c495_sub_51_bh2_16_pl.down
theorem c495_sub_51_bp59_10 : powLoop 59 78000000000 (boot495 7 (59+2)) 30 20295 39312 39312 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_51_bh1_11 c495_sub_51_bh2_16
theorem c495_sub_51_bo_9 : testOdd (bootStep495 7 20295 39312) 1 59 = true := testOdd_one (or_right_true c495_sub_51_bp59_10)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_21_pl : PLift (testOdd (bootStep495 6 1237995 2437344) 80 63 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_21 : testOdd (bootStep495 6 1237995 2437344) 80 63 = true := c495_sub_51_bo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_22_pl : PLift (testOdd (bootStep495 6 1237995 2437344) 51 223 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_22 : testOdd (bootStep495 6 1237995 2437344) 51 223 = true := c495_sub_51_bo_22_pl.down
theorem c495_sub_51_bc_23 : testOdd (bootStep495 6 1237995 2437344) 131 63 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bo_21 c495_sub_51_bo_22
theorem c495_sub_51_eb_20 : boot495 7 63 1237995 2437344 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_51_bc_23
theorem c495_sub_51_bh1_19 : (Nat.ble 78000000000 1237995 || (boot495 7 (61+2)) 1237995 2437344) = true := or_right_true c495_sub_51_eb_20
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bh2_24_pl : PLift (powLoop 61 78000000000 (boot495 7 (61+2)) 29 1237995 2437344 39312 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bh2_24 : powLoop 61 78000000000 (boot495 7 (61+2)) 29 1237995 2437344 39312 = true := c495_sub_51_bh2_24_pl.down
theorem c495_sub_51_bp61_18 : powLoop 61 78000000000 (boot495 7 (61+2)) 30 20295 39312 39312 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_51_bh1_19 c495_sub_51_bh2_24
theorem c495_sub_51_bo_17 : testOdd (bootStep495 7 20295 39312) 1 61 = true := testOdd_one (or_right_true c495_sub_51_bp61_18)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_25_pl : PLift (testOdd (bootStep495 7 20295 39312) 4 63 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_25 : testOdd (bootStep495 7 20295 39312) 4 63 = true := c495_sub_51_bo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_26_pl : PLift (testOdd (bootStep495 7 20295 39312) 1 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_26 : testOdd (bootStep495 7 20295 39312) 1 71 = true := c495_sub_51_bo_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_27_pl : PLift (testOdd (bootStep495 7 20295 39312) 2 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_27 : testOdd (bootStep495 7 20295 39312) 2 73 = true := c495_sub_51_bo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_28_pl : PLift (testOdd (bootStep495 7 20295 39312) 3 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_28 : testOdd (bootStep495 7 20295 39312) 3 77 = true := c495_sub_51_bo_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_29_pl : PLift (testOdd (bootStep495 7 20295 39312) 4 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_29 : testOdd (bootStep495 7 20295 39312) 4 83 = true := c495_sub_51_bo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_30_pl : PLift (testOdd (bootStep495 7 20295 39312) 8 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_30 : testOdd (bootStep495 7 20295 39312) 8 91 = true := c495_sub_51_bo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_51_bo_31_pl : PLift (testOdd (bootStep495 7 20295 39312) 59 107 = true) := ⟨by decide +kernel⟩
theorem c495_sub_51_bo_31 : testOdd (bootStep495 7 20295 39312) 59 107 = true := c495_sub_51_bo_31_pl.down
theorem c495_sub_51_bc_32 : testOdd (bootStep495 7 20295 39312) 3 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bo_1 c495_sub_51_bo_2
theorem c495_sub_51_bc_33 : testOdd (bootStep495 7 20295 39312) 5 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_32 c495_sub_51_bo_3
theorem c495_sub_51_bc_34 : testOdd (bootStep495 7 20295 39312) 6 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_33 c495_sub_51_bo_4
theorem c495_sub_51_bc_35 : testOdd (bootStep495 7 20295 39312) 8 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_34 c495_sub_51_bo_8
theorem c495_sub_51_bc_36 : testOdd (bootStep495 7 20295 39312) 9 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_35 c495_sub_51_bo_9
theorem c495_sub_51_bc_37 : testOdd (bootStep495 7 20295 39312) 10 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_36 c495_sub_51_bo_17
theorem c495_sub_51_bc_38 : testOdd (bootStep495 7 20295 39312) 14 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_37 c495_sub_51_bo_25
theorem c495_sub_51_bc_39 : testOdd (bootStep495 7 20295 39312) 15 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_38 c495_sub_51_bo_26
theorem c495_sub_51_bc_40 : testOdd (bootStep495 7 20295 39312) 17 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_39 c495_sub_51_bo_27
theorem c495_sub_51_bc_41 : testOdd (bootStep495 7 20295 39312) 20 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_40 c495_sub_51_bo_28
theorem c495_sub_51_bc_42 : testOdd (bootStep495 7 20295 39312) 24 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_41 c495_sub_51_bo_29
theorem c495_sub_51_bc_43 : testOdd (bootStep495 7 20295 39312) 32 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_42 c495_sub_51_bo_30
theorem c495_sub_51_bc_44 : testOdd (bootStep495 7 20295 39312) 91 43 = true := testOdd_split_eq (by decide) (by decide) c495_sub_51_bc_43 c495_sub_51_bo_31
theorem c495_eb_50 : boot495 8 43 20295 39312 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_51_bc_44
theorem c495_h1_49 : (Nat.ble 78000000000 20295 || (boot495 8 (41+2)) 20295 39312) = true := or_right_true c495_eb_50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_52_pl : PLift (powLoop 41 78000000000 (boot495 8 (41+2)) 29 20295 39312 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_52 : powLoop 41 78000000000 (boot495 8 (41+2)) 29 20295 39312 936 = true := c495_h2_52_pl.down
theorem c495_p41_48 : powLoop 41 78000000000 (boot495 8 (41+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_49 c495_h2_52
theorem c495_o_47 : testOdd scanStep495 1 41 = true := testOdd_one (or_right_true c495_p41_48)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_1_pl : PLift (testOdd (bootStep495 7 21285 41184) 1 45 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_1 : testOdd (bootStep495 7 21285 41184) 1 45 = true := c495_sub_57_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bh1_4_pl : PLift ((Nat.ble 78000000000 1000395 || (boot495 7 (47+2)) 1000395 1976832) = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bh1_4 : (Nat.ble 78000000000 1000395 || (boot495 7 (47+2)) 1000395 1976832) = true := c495_sub_57_bh1_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bh2_5_pl : PLift (powLoop 47 78000000000 (boot495 7 (47+2)) 29 1000395 1976832 41184 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bh2_5 : powLoop 47 78000000000 (boot495 7 (47+2)) 29 1000395 1976832 41184 = true := c495_sub_57_bh2_5_pl.down
theorem c495_sub_57_bp47_3 : powLoop 47 78000000000 (boot495 7 (47+2)) 30 21285 41184 41184 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_57_bh1_4 c495_sub_57_bh2_5
theorem c495_sub_57_bo_2 : testOdd (bootStep495 7 21285 41184) 1 47 = true := testOdd_one (or_right_true c495_sub_57_bp47_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bh1_8_pl : PLift ((Nat.ble 78000000000 1042965 || (boot495 7 (49+2)) 1042965 2059200) = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bh1_8 : (Nat.ble 78000000000 1042965 || (boot495 7 (49+2)) 1042965 2059200) = true := c495_sub_57_bh1_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bh2_9_pl : PLift (powLoop 49 78000000000 (boot495 7 (49+2)) 29 1042965 2059200 41184 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bh2_9 : powLoop 49 78000000000 (boot495 7 (49+2)) 29 1042965 2059200 41184 = true := c495_sub_57_bh2_9_pl.down
theorem c495_sub_57_bp49_7 : powLoop 49 78000000000 (boot495 7 (49+2)) 30 21285 41184 41184 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_57_bh1_8 c495_sub_57_bh2_9
theorem c495_sub_57_bo_6 : testOdd (bootStep495 7 21285 41184) 1 49 = true := testOdd_one (or_right_true c495_sub_57_bp49_7)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_10_pl : PLift (testOdd (bootStep495 7 21285 41184) 1 51 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_10 : testOdd (bootStep495 7 21285 41184) 1 51 = true := c495_sub_57_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_15_pl : PLift (testOdd (bootStep495 6 1128105 2223936) 69 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_15 : testOdd (bootStep495 6 1128105 2223936) 69 55 = true := c495_sub_57_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_16_pl : PLift (testOdd (bootStep495 6 1128105 2223936) 79 193 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_16 : testOdd (bootStep495 6 1128105 2223936) 79 193 = true := c495_sub_57_bo_16_pl.down
theorem c495_sub_57_bc_17 : testOdd (bootStep495 6 1128105 2223936) 148 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bo_15 c495_sub_57_bo_16
theorem c495_sub_57_eb_14 : boot495 7 55 1128105 2223936 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_57_bc_17
theorem c495_sub_57_bh1_13 : (Nat.ble 78000000000 1128105 || (boot495 7 (53+2)) 1128105 2223936) = true := or_right_true c495_sub_57_eb_14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bh2_18_pl : PLift (powLoop 53 78000000000 (boot495 7 (53+2)) 29 1128105 2223936 41184 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bh2_18 : powLoop 53 78000000000 (boot495 7 (53+2)) 29 1128105 2223936 41184 = true := c495_sub_57_bh2_18_pl.down
theorem c495_sub_57_bp53_12 : powLoop 53 78000000000 (boot495 7 (53+2)) 30 21285 41184 41184 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_57_bh1_13 c495_sub_57_bh2_18
theorem c495_sub_57_bo_11 : testOdd (bootStep495 7 21285 41184) 1 53 = true := testOdd_one (or_right_true c495_sub_57_bp53_12)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_19_pl : PLift (testOdd (bootStep495 7 21285 41184) 2 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_19 : testOdd (bootStep495 7 21285 41184) 2 55 = true := c495_sub_57_bo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_24_pl : PLift (testOdd (bootStep495 6 1255815 2471040) 65 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_24 : testOdd (bootStep495 6 1255815 2471040) 65 61 = true := c495_sub_57_bo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_25_pl : PLift (testOdd (bootStep495 6 1255815 2471040) 60 191 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_25 : testOdd (bootStep495 6 1255815 2471040) 60 191 = true := c495_sub_57_bo_25_pl.down
theorem c495_sub_57_bc_26 : testOdd (bootStep495 6 1255815 2471040) 125 61 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bo_24 c495_sub_57_bo_25
theorem c495_sub_57_eb_23 : boot495 7 61 1255815 2471040 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_57_bc_26
theorem c495_sub_57_bh1_22 : (Nat.ble 78000000000 1255815 || (boot495 7 (59+2)) 1255815 2471040) = true := or_right_true c495_sub_57_eb_23
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bh2_27_pl : PLift (powLoop 59 78000000000 (boot495 7 (59+2)) 29 1255815 2471040 41184 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bh2_27 : powLoop 59 78000000000 (boot495 7 (59+2)) 29 1255815 2471040 41184 = true := c495_sub_57_bh2_27_pl.down
theorem c495_sub_57_bp59_21 : powLoop 59 78000000000 (boot495 7 (59+2)) 30 21285 41184 41184 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_57_bh1_22 c495_sub_57_bh2_27
theorem c495_sub_57_bo_20 : testOdd (bootStep495 7 21285 41184) 1 59 = true := testOdd_one (or_right_true c495_sub_57_bp59_21)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_28_pl : PLift (testOdd (bootStep495 7 21285 41184) 3 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_28 : testOdd (bootStep495 7 21285 41184) 3 61 = true := c495_sub_57_bo_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_29_pl : PLift (testOdd (bootStep495 7 21285 41184) 2 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_29 : testOdd (bootStep495 7 21285 41184) 2 67 = true := c495_sub_57_bo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_30_pl : PLift (testOdd (bootStep495 7 21285 41184) 1 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_30 : testOdd (bootStep495 7 21285 41184) 1 71 = true := c495_sub_57_bo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_31_pl : PLift (testOdd (bootStep495 7 21285 41184) 2 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_31 : testOdd (bootStep495 7 21285 41184) 2 73 = true := c495_sub_57_bo_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_32_pl : PLift (testOdd (bootStep495 7 21285 41184) 3 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_32 : testOdd (bootStep495 7 21285 41184) 3 77 = true := c495_sub_57_bo_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_33_pl : PLift (testOdd (bootStep495 7 21285 41184) 7 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_33 : testOdd (bootStep495 7 21285 41184) 7 83 = true := c495_sub_57_bo_33_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_34_pl : PLift (testOdd (bootStep495 7 21285 41184) 21 97 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_34 : testOdd (bootStep495 7 21285 41184) 21 97 = true := c495_sub_57_bo_34_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_57_bo_35_pl : PLift (testOdd (bootStep495 7 21285 41184) 39 139 = true) := ⟨by decide +kernel⟩
theorem c495_sub_57_bo_35 : testOdd (bootStep495 7 21285 41184) 39 139 = true := c495_sub_57_bo_35_pl.down
theorem c495_sub_57_bc_36 : testOdd (bootStep495 7 21285 41184) 2 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bo_1 c495_sub_57_bo_2
theorem c495_sub_57_bc_37 : testOdd (bootStep495 7 21285 41184) 3 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_36 c495_sub_57_bo_6
theorem c495_sub_57_bc_38 : testOdd (bootStep495 7 21285 41184) 4 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_37 c495_sub_57_bo_10
theorem c495_sub_57_bc_39 : testOdd (bootStep495 7 21285 41184) 5 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_38 c495_sub_57_bo_11
theorem c495_sub_57_bc_40 : testOdd (bootStep495 7 21285 41184) 7 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_39 c495_sub_57_bo_19
theorem c495_sub_57_bc_41 : testOdd (bootStep495 7 21285 41184) 8 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_40 c495_sub_57_bo_20
theorem c495_sub_57_bc_42 : testOdd (bootStep495 7 21285 41184) 11 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_41 c495_sub_57_bo_28
theorem c495_sub_57_bc_43 : testOdd (bootStep495 7 21285 41184) 13 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_42 c495_sub_57_bo_29
theorem c495_sub_57_bc_44 : testOdd (bootStep495 7 21285 41184) 14 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_43 c495_sub_57_bo_30
theorem c495_sub_57_bc_45 : testOdd (bootStep495 7 21285 41184) 16 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_44 c495_sub_57_bo_31
theorem c495_sub_57_bc_46 : testOdd (bootStep495 7 21285 41184) 19 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_45 c495_sub_57_bo_32
theorem c495_sub_57_bc_47 : testOdd (bootStep495 7 21285 41184) 26 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_46 c495_sub_57_bo_33
theorem c495_sub_57_bc_48 : testOdd (bootStep495 7 21285 41184) 47 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_47 c495_sub_57_bo_34
theorem c495_sub_57_bc_49 : testOdd (bootStep495 7 21285 41184) 86 45 = true := testOdd_split_eq (by decide) (by decide) c495_sub_57_bc_48 c495_sub_57_bo_35
theorem c495_eb_56 : boot495 8 45 21285 41184 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_57_bc_49
theorem c495_h1_55 : (Nat.ble 78000000000 21285 || (boot495 8 (43+2)) 21285 41184) = true := or_right_true c495_eb_56
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_58_pl : PLift (powLoop 43 78000000000 (boot495 8 (43+2)) 29 21285 41184 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_58 : powLoop 43 78000000000 (boot495 8 (43+2)) 29 21285 41184 936 = true := c495_h2_58_pl.down
theorem c495_p43_54 : powLoop 43 78000000000 (boot495 8 (43+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_55 c495_h2_58
theorem c495_o_53 : testOdd scanStep495 1 43 = true := testOdd_one (or_right_true c495_p43_54)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_59_pl : PLift (testOdd scanStep495 1 45 = true) := ⟨by decide +kernel⟩
theorem c495_o_59 : testOdd scanStep495 1 45 = true := c495_o_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_5_pl : PLift (testOdd (bootStep495 6 1139985 2246400) 61 51 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_5 : testOdd (bootStep495 6 1139985 2246400) 61 51 = true := c495_sub_64_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_6_pl : PLift (testOdd (bootStep495 6 1139985 2246400) 84 173 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_6 : testOdd (bootStep495 6 1139985 2246400) 84 173 = true := c495_sub_64_bo_6_pl.down
theorem c495_sub_64_bc_7 : testOdd (bootStep495 6 1139985 2246400) 145 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bo_5 c495_sub_64_bo_6
theorem c495_sub_64_eb_4 : boot495 7 51 1139985 2246400 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_64_bc_7
theorem c495_sub_64_bh1_3 : (Nat.ble 78000000000 1139985 || (boot495 7 (49+2)) 1139985 2246400) = true := or_right_true c495_sub_64_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bh2_8_pl : PLift (powLoop 49 78000000000 (boot495 7 (49+2)) 29 1139985 2246400 44928 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bh2_8 : powLoop 49 78000000000 (boot495 7 (49+2)) 29 1139985 2246400 44928 = true := c495_sub_64_bh2_8_pl.down
theorem c495_sub_64_bp49_2 : powLoop 49 78000000000 (boot495 7 (49+2)) 30 23265 44928 44928 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_64_bh1_3 c495_sub_64_bh2_8
theorem c495_sub_64_bo_1 : testOdd (bootStep495 7 23265 44928) 1 49 = true := testOdd_one (or_right_true c495_sub_64_bp49_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_9_pl : PLift (testOdd (bootStep495 7 23265 44928) 1 51 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_9 : testOdd (bootStep495 7 23265 44928) 1 51 = true := c495_sub_64_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_14_pl : PLift (testOdd (bootStep495 6 1233045 2426112) 63 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_14 : testOdd (bootStep495 6 1233045 2426112) 63 55 = true := c495_sub_64_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_15_pl : PLift (testOdd (bootStep495 6 1233045 2426112) 65 181 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_15 : testOdd (bootStep495 6 1233045 2426112) 65 181 = true := c495_sub_64_bo_15_pl.down
theorem c495_sub_64_bc_16 : testOdd (bootStep495 6 1233045 2426112) 128 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bo_14 c495_sub_64_bo_15
theorem c495_sub_64_eb_13 : boot495 7 55 1233045 2426112 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_64_bc_16
theorem c495_sub_64_bh1_12 : (Nat.ble 78000000000 1233045 || (boot495 7 (53+2)) 1233045 2426112) = true := or_right_true c495_sub_64_eb_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bh2_17_pl : PLift (powLoop 53 78000000000 (boot495 7 (53+2)) 29 1233045 2426112 44928 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bh2_17 : powLoop 53 78000000000 (boot495 7 (53+2)) 29 1233045 2426112 44928 = true := c495_sub_64_bh2_17_pl.down
theorem c495_sub_64_bp53_11 : powLoop 53 78000000000 (boot495 7 (53+2)) 30 23265 44928 44928 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_64_bh1_12 c495_sub_64_bh2_17
theorem c495_sub_64_bo_10 : testOdd (bootStep495 7 23265 44928) 1 53 = true := testOdd_one (or_right_true c495_sub_64_bp53_11)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_18_pl : PLift (testOdd (bootStep495 7 23265 44928) 3 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_18 : testOdd (bootStep495 7 23265 44928) 3 55 = true := c495_sub_64_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_19_pl : PLift (testOdd (bootStep495 7 23265 44928) 3 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_19 : testOdd (bootStep495 7 23265 44928) 3 61 = true := c495_sub_64_bo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_20_pl : PLift (testOdd (bootStep495 7 23265 44928) 2 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_20 : testOdd (bootStep495 7 23265 44928) 2 67 = true := c495_sub_64_bo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_21_pl : PLift (testOdd (bootStep495 7 23265 44928) 1 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_21 : testOdd (bootStep495 7 23265 44928) 1 71 = true := c495_sub_64_bo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_22_pl : PLift (testOdd (bootStep495 7 23265 44928) 3 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_22 : testOdd (bootStep495 7 23265 44928) 3 73 = true := c495_sub_64_bo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_23_pl : PLift (testOdd (bootStep495 7 23265 44928) 6 79 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_23 : testOdd (bootStep495 7 23265 44928) 6 79 = true := c495_sub_64_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_24_pl : PLift (testOdd (bootStep495 7 23265 44928) 20 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_24 : testOdd (bootStep495 7 23265 44928) 20 91 = true := c495_sub_64_bo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_64_bo_25_pl : PLift (testOdd (bootStep495 7 23265 44928) 40 131 = true) := ⟨by decide +kernel⟩
theorem c495_sub_64_bo_25 : testOdd (bootStep495 7 23265 44928) 40 131 = true := c495_sub_64_bo_25_pl.down
theorem c495_sub_64_bc_26 : testOdd (bootStep495 7 23265 44928) 2 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bo_1 c495_sub_64_bo_9
theorem c495_sub_64_bc_27 : testOdd (bootStep495 7 23265 44928) 3 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_26 c495_sub_64_bo_10
theorem c495_sub_64_bc_28 : testOdd (bootStep495 7 23265 44928) 6 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_27 c495_sub_64_bo_18
theorem c495_sub_64_bc_29 : testOdd (bootStep495 7 23265 44928) 9 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_28 c495_sub_64_bo_19
theorem c495_sub_64_bc_30 : testOdd (bootStep495 7 23265 44928) 11 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_29 c495_sub_64_bo_20
theorem c495_sub_64_bc_31 : testOdd (bootStep495 7 23265 44928) 12 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_30 c495_sub_64_bo_21
theorem c495_sub_64_bc_32 : testOdd (bootStep495 7 23265 44928) 15 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_31 c495_sub_64_bo_22
theorem c495_sub_64_bc_33 : testOdd (bootStep495 7 23265 44928) 21 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_32 c495_sub_64_bo_23
theorem c495_sub_64_bc_34 : testOdd (bootStep495 7 23265 44928) 41 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_33 c495_sub_64_bo_24
theorem c495_sub_64_bc_35 : testOdd (bootStep495 7 23265 44928) 81 49 = true := testOdd_split_eq (by decide) (by decide) c495_sub_64_bc_34 c495_sub_64_bo_25
theorem c495_eb_63 : boot495 8 49 23265 44928 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_64_bc_35
theorem c495_h1_62 : (Nat.ble 78000000000 23265 || (boot495 8 (47+2)) 23265 44928) = true := or_right_true c495_eb_63
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_65_pl : PLift (powLoop 47 78000000000 (boot495 8 (47+2)) 29 23265 44928 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_65 : powLoop 47 78000000000 (boot495 8 (47+2)) 29 23265 44928 936 = true := c495_h2_65_pl.down
theorem c495_p47_61 : powLoop 47 78000000000 (boot495 8 (47+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_62 c495_h2_65
theorem c495_o_60 : testOdd scanStep495 1 47 = true := testOdd_one (or_right_true c495_p47_61)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_1_pl : PLift (testOdd (bootStep495 7 24255 46800) 1 51 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_1 : testOdd (bootStep495 7 24255 46800) 1 51 = true := c495_sub_70_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_6_pl : PLift (testOdd (bootStep495 6 1285515 2527200) 63 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_6 : testOdd (bootStep495 6 1285515 2527200) 63 55 = true := c495_sub_70_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_7_pl : PLift (testOdd (bootStep495 6 1285515 2527200) 87 181 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_7 : testOdd (bootStep495 6 1285515 2527200) 87 181 = true := c495_sub_70_bo_7_pl.down
theorem c495_sub_70_bc_8 : testOdd (bootStep495 6 1285515 2527200) 150 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bo_6 c495_sub_70_bo_7
theorem c495_sub_70_eb_5 : boot495 7 55 1285515 2527200 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_70_bc_8
theorem c495_sub_70_bh1_4 : (Nat.ble 78000000000 1285515 || (boot495 7 (53+2)) 1285515 2527200) = true := or_right_true c495_sub_70_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bh2_9_pl : PLift (powLoop 53 78000000000 (boot495 7 (53+2)) 29 1285515 2527200 46800 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bh2_9 : powLoop 53 78000000000 (boot495 7 (53+2)) 29 1285515 2527200 46800 = true := c495_sub_70_bh2_9_pl.down
theorem c495_sub_70_bp53_3 : powLoop 53 78000000000 (boot495 7 (53+2)) 30 24255 46800 46800 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_sub_70_bh1_4 c495_sub_70_bh2_9
theorem c495_sub_70_bo_2 : testOdd (bootStep495 7 24255 46800) 1 53 = true := testOdd_one (or_right_true c495_sub_70_bp53_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_10_pl : PLift (testOdd (bootStep495 7 24255 46800) 3 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_10 : testOdd (bootStep495 7 24255 46800) 3 55 = true := c495_sub_70_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_11_pl : PLift (testOdd (bootStep495 7 24255 46800) 3 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_11 : testOdd (bootStep495 7 24255 46800) 3 61 = true := c495_sub_70_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_12_pl : PLift (testOdd (bootStep495 7 24255 46800) 2 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_12 : testOdd (bootStep495 7 24255 46800) 2 67 = true := c495_sub_70_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_13_pl : PLift (testOdd (bootStep495 7 24255 46800) 3 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_13 : testOdd (bootStep495 7 24255 46800) 3 71 = true := c495_sub_70_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_14_pl : PLift (testOdd (bootStep495 7 24255 46800) 3 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_14 : testOdd (bootStep495 7 24255 46800) 3 77 = true := c495_sub_70_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_15_pl : PLift (testOdd (bootStep495 7 24255 46800) 9 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_15 : testOdd (bootStep495 7 24255 46800) 9 83 = true := c495_sub_70_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_70_bo_16_pl : PLift (testOdd (bootStep495 7 24255 46800) 51 101 = true) := ⟨by decide +kernel⟩
theorem c495_sub_70_bo_16 : testOdd (bootStep495 7 24255 46800) 51 101 = true := c495_sub_70_bo_16_pl.down
theorem c495_sub_70_bc_17 : testOdd (bootStep495 7 24255 46800) 2 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bo_1 c495_sub_70_bo_2
theorem c495_sub_70_bc_18 : testOdd (bootStep495 7 24255 46800) 5 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_17 c495_sub_70_bo_10
theorem c495_sub_70_bc_19 : testOdd (bootStep495 7 24255 46800) 8 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_18 c495_sub_70_bo_11
theorem c495_sub_70_bc_20 : testOdd (bootStep495 7 24255 46800) 10 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_19 c495_sub_70_bo_12
theorem c495_sub_70_bc_21 : testOdd (bootStep495 7 24255 46800) 13 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_20 c495_sub_70_bo_13
theorem c495_sub_70_bc_22 : testOdd (bootStep495 7 24255 46800) 16 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_21 c495_sub_70_bo_14
theorem c495_sub_70_bc_23 : testOdd (bootStep495 7 24255 46800) 25 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_22 c495_sub_70_bo_15
theorem c495_sub_70_bc_24 : testOdd (bootStep495 7 24255 46800) 76 51 = true := testOdd_split_eq (by decide) (by decide) c495_sub_70_bc_23 c495_sub_70_bo_16
theorem c495_eb_69 : boot495 8 51 24255 46800 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_70_bc_24
theorem c495_h1_68 : (Nat.ble 78000000000 24255 || (boot495 8 (49+2)) 24255 46800) = true := or_right_true c495_eb_69
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_71_pl : PLift (powLoop 49 78000000000 (boot495 8 (49+2)) 29 24255 46800 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_71 : powLoop 49 78000000000 (boot495 8 (49+2)) 29 24255 46800 936 = true := c495_h2_71_pl.down
theorem c495_p49_67 : powLoop 49 78000000000 (boot495 8 (49+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_68 c495_h2_71
theorem c495_o_66 : testOdd scanStep495 1 49 = true := testOdd_one (or_right_true c495_p49_67)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_72_pl : PLift (testOdd scanStep495 1 51 = true) := ⟨by decide +kernel⟩
theorem c495_o_72 : testOdd scanStep495 1 51 = true := c495_o_72_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_77_bo_1_pl : PLift (testOdd (bootStep495 7 26235 50544) 3 55 = true) := ⟨by decide +kernel⟩
theorem c495_sub_77_bo_1 : testOdd (bootStep495 7 26235 50544) 3 55 = true := c495_sub_77_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_77_bo_2_pl : PLift (testOdd (bootStep495 7 26235 50544) 3 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_77_bo_2 : testOdd (bootStep495 7 26235 50544) 3 61 = true := c495_sub_77_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_77_bo_3_pl : PLift (testOdd (bootStep495 7 26235 50544) 3 67 = true) := ⟨by decide +kernel⟩
theorem c495_sub_77_bo_3 : testOdd (bootStep495 7 26235 50544) 3 67 = true := c495_sub_77_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_77_bo_4_pl : PLift (testOdd (bootStep495 7 26235 50544) 3 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_77_bo_4 : testOdd (bootStep495 7 26235 50544) 3 73 = true := c495_sub_77_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_77_bo_5_pl : PLift (testOdd (bootStep495 7 26235 50544) 9 79 = true) := ⟨by decide +kernel⟩
theorem c495_sub_77_bo_5 : testOdd (bootStep495 7 26235 50544) 9 79 = true := c495_sub_77_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_77_bo_6_pl : PLift (testOdd (bootStep495 7 26235 50544) 50 97 = true) := ⟨by decide +kernel⟩
theorem c495_sub_77_bo_6 : testOdd (bootStep495 7 26235 50544) 50 97 = true := c495_sub_77_bo_6_pl.down
theorem c495_sub_77_bc_7 : testOdd (bootStep495 7 26235 50544) 6 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_77_bo_1 c495_sub_77_bo_2
theorem c495_sub_77_bc_8 : testOdd (bootStep495 7 26235 50544) 9 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_77_bc_7 c495_sub_77_bo_3
theorem c495_sub_77_bc_9 : testOdd (bootStep495 7 26235 50544) 12 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_77_bc_8 c495_sub_77_bo_4
theorem c495_sub_77_bc_10 : testOdd (bootStep495 7 26235 50544) 21 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_77_bc_9 c495_sub_77_bo_5
theorem c495_sub_77_bc_11 : testOdd (bootStep495 7 26235 50544) 71 55 = true := testOdd_split_eq (by decide) (by decide) c495_sub_77_bc_10 c495_sub_77_bo_6
theorem c495_eb_76 : boot495 8 55 26235 50544 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_77_bc_11
theorem c495_h1_75 : (Nat.ble 78000000000 26235 || (boot495 8 (53+2)) 26235 50544) = true := or_right_true c495_eb_76
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_78_pl : PLift (powLoop 53 78000000000 (boot495 8 (53+2)) 29 26235 50544 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_78 : powLoop 53 78000000000 (boot495 8 (53+2)) 29 26235 50544 936 = true := c495_h2_78_pl.down
theorem c495_p53_74 : powLoop 53 78000000000 (boot495 8 (53+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_75 c495_h2_78
theorem c495_o_73 : testOdd scanStep495 1 53 = true := testOdd_one (or_right_true c495_p53_74)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_79_pl : PLift (testOdd scanStep495 2 55 = true) := ⟨by decide +kernel⟩
theorem c495_o_79 : testOdd scanStep495 2 55 = true := c495_o_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_84_bo_1_pl : PLift (testOdd (bootStep495 7 29205 56160) 5 61 = true) := ⟨by decide +kernel⟩
theorem c495_sub_84_bo_1 : testOdd (bootStep495 7 29205 56160) 5 61 = true := c495_sub_84_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_84_bo_2_pl : PLift (testOdd (bootStep495 7 29205 56160) 3 71 = true) := ⟨by decide +kernel⟩
theorem c495_sub_84_bo_2 : testOdd (bootStep495 7 29205 56160) 3 71 = true := c495_sub_84_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_84_bo_3_pl : PLift (testOdd (bootStep495 7 29205 56160) 7 77 = true) := ⟨by decide +kernel⟩
theorem c495_sub_84_bo_3 : testOdd (bootStep495 7 29205 56160) 7 77 = true := c495_sub_84_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_84_bo_4_pl : PLift (testOdd (bootStep495 7 29205 56160) 46 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_84_bo_4 : testOdd (bootStep495 7 29205 56160) 46 91 = true := c495_sub_84_bo_4_pl.down
theorem c495_sub_84_bc_5 : testOdd (bootStep495 7 29205 56160) 8 61 = true := testOdd_split_eq (by decide) (by decide) c495_sub_84_bo_1 c495_sub_84_bo_2
theorem c495_sub_84_bc_6 : testOdd (bootStep495 7 29205 56160) 15 61 = true := testOdd_split_eq (by decide) (by decide) c495_sub_84_bc_5 c495_sub_84_bo_3
theorem c495_sub_84_bc_7 : testOdd (bootStep495 7 29205 56160) 61 61 = true := testOdd_split_eq (by decide) (by decide) c495_sub_84_bc_6 c495_sub_84_bo_4
theorem c495_eb_83 : boot495 8 61 29205 56160 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_84_bc_7
theorem c495_h1_82 : (Nat.ble 78000000000 29205 || (boot495 8 (59+2)) 29205 56160) = true := or_right_true c495_eb_83
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_85_pl : PLift (powLoop 59 78000000000 (boot495 8 (59+2)) 29 29205 56160 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_85 : powLoop 59 78000000000 (boot495 8 (59+2)) 29 29205 56160 936 = true := c495_h2_85_pl.down
theorem c495_p59_81 : powLoop 59 78000000000 (boot495 8 (59+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_82 c495_h2_85
theorem c495_o_80 : testOdd scanStep495 1 59 = true := testOdd_one (or_right_true c495_p59_81)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_90_bo_1_pl : PLift (testOdd (bootStep495 7 30195 58032) 5 63 = true) := ⟨by decide +kernel⟩
theorem c495_sub_90_bo_1 : testOdd (bootStep495 7 30195 58032) 5 63 = true := c495_sub_90_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_90_bo_2_pl : PLift (testOdd (bootStep495 7 30195 58032) 5 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_90_bo_2 : testOdd (bootStep495 7 30195 58032) 5 73 = true := c495_sub_90_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_90_bo_3_pl : PLift (testOdd (bootStep495 7 30195 58032) 50 83 = true) := ⟨by decide +kernel⟩
theorem c495_sub_90_bo_3 : testOdd (bootStep495 7 30195 58032) 50 83 = true := c495_sub_90_bo_3_pl.down
theorem c495_sub_90_bc_4 : testOdd (bootStep495 7 30195 58032) 10 63 = true := testOdd_split_eq (by decide) (by decide) c495_sub_90_bo_1 c495_sub_90_bo_2
theorem c495_sub_90_bc_5 : testOdd (bootStep495 7 30195 58032) 60 63 = true := testOdd_split_eq (by decide) (by decide) c495_sub_90_bc_4 c495_sub_90_bo_3
theorem c495_eb_89 : boot495 8 63 30195 58032 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_90_bc_5
theorem c495_h1_88 : (Nat.ble 78000000000 30195 || (boot495 8 (61+2)) 30195 58032) = true := or_right_true c495_eb_89
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_91_pl : PLift (powLoop 61 78000000000 (boot495 8 (61+2)) 29 30195 58032 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_91 : powLoop 61 78000000000 (boot495 8 (61+2)) 29 30195 58032 936 = true := c495_h2_91_pl.down
theorem c495_p61_87 : powLoop 61 78000000000 (boot495 8 (61+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_88 c495_h2_91
theorem c495_o_86 : testOdd scanStep495 1 61 = true := testOdd_one (or_right_true c495_p61_87)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_92_pl : PLift (testOdd scanStep495 2 63 = true) := ⟨by decide +kernel⟩
theorem c495_o_92 : testOdd scanStep495 2 63 = true := c495_o_92_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_97_bo_1_pl : PLift (testOdd (bootStep495 7 33165 63648) 5 69 = true) := ⟨by decide +kernel⟩
theorem c495_sub_97_bo_1 : testOdd (bootStep495 7 33165 63648) 5 69 = true := c495_sub_97_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_97_bo_2_pl : PLift (testOdd (bootStep495 7 33165 63648) 48 79 = true) := ⟨by decide +kernel⟩
theorem c495_sub_97_bo_2 : testOdd (bootStep495 7 33165 63648) 48 79 = true := c495_sub_97_bo_2_pl.down
theorem c495_sub_97_bc_3 : testOdd (bootStep495 7 33165 63648) 53 69 = true := testOdd_split_eq (by decide) (by decide) c495_sub_97_bo_1 c495_sub_97_bo_2
theorem c495_eb_96 : boot495 8 69 33165 63648 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_97_bc_3
theorem c495_h1_95 : (Nat.ble 78000000000 33165 || (boot495 8 (67+2)) 33165 63648) = true := or_right_true c495_eb_96
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_98_pl : PLift (powLoop 67 78000000000 (boot495 8 (67+2)) 29 33165 63648 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_98 : powLoop 67 78000000000 (boot495 8 (67+2)) 29 33165 63648 936 = true := c495_h2_98_pl.down
theorem c495_p67_94 : powLoop 67 78000000000 (boot495 8 (67+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_95 c495_h2_98
theorem c495_o_93 : testOdd scanStep495 1 67 = true := testOdd_one (or_right_true c495_p67_94)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_99_pl : PLift (testOdd scanStep495 1 69 = true) := ⟨by decide +kernel⟩
theorem c495_o_99 : testOdd scanStep495 1 69 = true := c495_o_99_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_104_bo_1_pl : PLift (testOdd (bootStep495 7 35145 67392) 9 73 = true) := ⟨by decide +kernel⟩
theorem c495_sub_104_bo_1 : testOdd (bootStep495 7 35145 67392) 9 73 = true := c495_sub_104_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_104_bo_2_pl : PLift (testOdd (bootStep495 7 35145 67392) 42 91 = true) := ⟨by decide +kernel⟩
theorem c495_sub_104_bo_2 : testOdd (bootStep495 7 35145 67392) 42 91 = true := c495_sub_104_bo_2_pl.down
theorem c495_sub_104_bc_3 : testOdd (bootStep495 7 35145 67392) 51 73 = true := testOdd_split_eq (by decide) (by decide) c495_sub_104_bo_1 c495_sub_104_bo_2
theorem c495_eb_103 : boot495 8 73 35145 67392 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_104_bc_3
theorem c495_h1_102 : (Nat.ble 78000000000 35145 || (boot495 8 (71+2)) 35145 67392) = true := or_right_true c495_eb_103
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_105_pl : PLift (powLoop 71 78000000000 (boot495 8 (71+2)) 29 35145 67392 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_105 : powLoop 71 78000000000 (boot495 8 (71+2)) 29 35145 67392 936 = true := c495_h2_105_pl.down
theorem c495_p71_101 : powLoop 71 78000000000 (boot495 8 (71+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_102 c495_h2_105
theorem c495_o_100 : testOdd scanStep495 1 71 = true := testOdd_one (or_right_true c495_p71_101)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_110_bo_1_pl : PLift (testOdd (bootStep495 7 36135 69264) 32 75 = true) := ⟨by decide +kernel⟩
theorem c495_sub_110_bo_1 : testOdd (bootStep495 7 36135 69264) 32 75 = true := c495_sub_110_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_sub_110_bo_2_pl : PLift (testOdd (bootStep495 7 36135 69264) 18 139 = true) := ⟨by decide +kernel⟩
theorem c495_sub_110_bo_2 : testOdd (bootStep495 7 36135 69264) 18 139 = true := c495_sub_110_bo_2_pl.down
theorem c495_sub_110_bc_3 : testOdd (bootStep495 7 36135 69264) 50 75 = true := testOdd_split_eq (by decide) (by decide) c495_sub_110_bo_1 c495_sub_110_bo_2
theorem c495_eb_109 : boot495 8 75 36135 69264 = true := boot495_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c495_sub_110_bc_3
theorem c495_h1_108 : (Nat.ble 78000000000 36135 || (boot495 8 (73+2)) 36135 69264) = true := or_right_true c495_eb_109
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_h2_111_pl : PLift (powLoop 73 78000000000 (boot495 8 (73+2)) 29 36135 69264 936 = true) := ⟨by decide +kernel⟩
theorem c495_h2_111 : powLoop 73 78000000000 (boot495 8 (73+2)) 29 36135 69264 936 = true := c495_h2_111_pl.down
theorem c495_p73_107 : powLoop 73 78000000000 (boot495 8 (73+2)) 30 495 936 936 = true := powLoop_split_eq (by decide) (by decide) (by decide) c495_h1_108 c495_h2_111
theorem c495_o_106 : testOdd scanStep495 1 73 = true := testOdd_one (or_right_true c495_p73_107)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_112_pl : PLift (testOdd scanStep495 2 75 = true) := ⟨by decide +kernel⟩
theorem c495_o_112 : testOdd scanStep495 2 75 = true := c495_o_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_113_pl : PLift (testOdd scanStep495 5 79 = true) := ⟨by decide +kernel⟩
theorem c495_o_113 : testOdd scanStep495 5 79 = true := c495_o_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c495_o_114_pl : PLift (testOdd scanStep495 32 89 = true) := ⟨by decide +kernel⟩
theorem c495_o_114 : testOdd scanStep495 32 89 = true := c495_o_114_pl.down
theorem c495_c_115 : testOdd scanStep495 2 19 = true := testOdd_split_eq (by decide) (by decide) c495_o_1 c495_o_7
theorem c495_c_116 : testOdd scanStep495 3 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_115 c495_o_8
theorem c495_c_117 : testOdd scanStep495 5 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_116 c495_o_18
theorem c495_c_118 : testOdd scanStep495 6 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_117 c495_o_19
theorem c495_c_119 : testOdd scanStep495 7 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_118 c495_o_29
theorem c495_c_120 : testOdd scanStep495 9 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_119 c495_o_39
theorem c495_c_121 : testOdd scanStep495 10 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_120 c495_o_40
theorem c495_c_122 : testOdd scanStep495 11 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_121 c495_o_46
theorem c495_c_123 : testOdd scanStep495 12 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_122 c495_o_47
theorem c495_c_124 : testOdd scanStep495 13 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_123 c495_o_53
theorem c495_c_125 : testOdd scanStep495 14 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_124 c495_o_59
theorem c495_c_126 : testOdd scanStep495 15 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_125 c495_o_60
theorem c495_c_127 : testOdd scanStep495 16 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_126 c495_o_66
theorem c495_c_128 : testOdd scanStep495 17 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_127 c495_o_72
theorem c495_c_129 : testOdd scanStep495 18 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_128 c495_o_73
theorem c495_c_130 : testOdd scanStep495 20 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_129 c495_o_79
theorem c495_c_131 : testOdd scanStep495 21 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_130 c495_o_80
theorem c495_c_132 : testOdd scanStep495 22 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_131 c495_o_86
theorem c495_c_133 : testOdd scanStep495 24 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_132 c495_o_92
theorem c495_c_134 : testOdd scanStep495 25 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_133 c495_o_93
theorem c495_c_135 : testOdd scanStep495 26 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_134 c495_o_99
theorem c495_c_136 : testOdd scanStep495 27 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_135 c495_o_100
theorem c495_c_137 : testOdd scanStep495 28 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_136 c495_o_106
theorem c495_c_138 : testOdd scanStep495 30 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_137 c495_o_112
theorem c495_c_139 : testOdd scanStep495 35 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_138 c495_o_113
theorem c495_c_140 : testOdd scanStep495 67 19 = true := testOdd_split_eq (by decide) (by decide) c495_c_139 c495_o_114
theorem cert_boot495 : testRange 19 152 scanStep495 = true := c495_c_140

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

theorem cofactor_facts_495 {n v5 v11 : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) (_hv5 : 1 ≤ v5) (_hv11 : 1 ≤ v11) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: (11, v11) :: xs) :
    n = 9 * 5^v5 * 11^v11 * number xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: (11, v11) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, v5) :: (11, v11) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 9 * 5^v5 * 11^v11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * (11 ^ v11 * number xs)) = 9 * 5 ^ v5 * 11 ^ v11 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 v5 * (powerSum 11 v11 * divisorSum xs)) =
      ∑ d ∈ (3^2 * (5^v5 * (11^v11 * number xs))).divisors, d at h
    have hn' : 3^2 * (5^v5 * (11^v11 * number xs)) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide] at h
    linarith [show 13 * (powerSum 5 v5 * (powerSum 11 v11 * divisorSum xs)) =
      13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs by ring]
  let M := number ((5, v5) :: (11, v11) :: xs)
  let S := divisorSum ((5, v5) :: (11, v11) :: xs)
  have hM_eq : M = 5^v5 * 11^v11 * number xs := by dsimp [M, number_cons]; ring
  have hS_eq : S = powerSum 5 v5 * powerSum 11 v11 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons]; ring
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, v5) :: (11, v11) :: xs)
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


private theorem not_def_6435 : ¬ (6435 : ℕ).Deficient := by
  have hv : PrimeCoordinates [(3, 2), (5, 1), (11, 1), (13, 1)] := by
    refine ⟨?_, by decide⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  intro h
  have hlt := (deficient_iff_divisorSum_lt hv).mp h
  have hnum : number [(3, 2), (5, 1), (11, 1), (13, 1)] = 6435 := by decide
  have hsum : divisorSum [(3, 2), (5, 1), (11, 1), (13, 1)] = 13104 := by decide
  rw [hnum, hsum] at hlt; omega

private theorem not_def_8415 : ¬ (8415 : ℕ).Deficient := by
  have hv : PrimeCoordinates [(3, 2), (5, 1), (11, 1), (17, 1)] := by
    refine ⟨?_, by decide⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  intro h
  have hlt := (deficient_iff_divisorSum_lt hv).mp h
  have hnum : number [(3, 2), (5, 1), (11, 1), (17, 1)] = 8415 := by decide
  have hsum : divisorSum [(3, 2), (5, 1), (11, 1), (17, 1)] = 16848 := by decide
  rw [hnum, hsum] at hlt; omega

set_option maxHeartbeats 1200000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (_h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (h11b : 11 ∣ b) (hb5 : b.factorization 5 = 1) (hb11 : b.factorization 11 = 1)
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
  have q11 : 11 < q := largest 11 (Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩)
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
  have tail1 : TailFits 7 xs1 := tail.2.2.2.2.2
  obtain _ | ⟨⟨p11, v11⟩, xs2⟩ := xs1
  · simp at len
  have hp11_eq : p11 = 11 := by
    have h11mem : (11, n.factorization 11) ∈ (p11, v11) :: xs2 := by
      have h : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h11b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact h
    rcases List.mem_cons.mp h11mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p11 < 11 := (List.pairwise_cons.mp sorted1).1 _ h
      have hpmem : (p11, v11) ∈ primeCoordinates n := by
        rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpr : p11.Prime := tail1.2.2.1
      have hpdvd : p11 ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      have hpb : p11 ∣ b := by
        rcases hpr.dvd_mul.mp hpdvd with h | h
        · exact h
        · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h; omega
      have h7 : 7 ≤ p11 := tail1.1
      obtain ⟨kp, hkp⟩ := tail1.2.2.2.1
      have : p11 ≠ 7 := fun h => hn7b (h ▸ hpb)
      have : p11 ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
      omega
  subst hp11_eq
  have hv11 : 1 ≤ v11 := tail1.2.2.2.2.1
  have hv11_fac : v11 = b.factorization 11 := by
    have hmem : (11, v11) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hn11 : v11 = n.factorization 11 := (mem_primeCoordinates.mp hmem).2
    rw [hn11]; dsimp only [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simp [q11.ne]
  have tail2 : TailFits 13 xs2 := tail1.2.2.2.2.2
  have len2 : 3 ≤ xs2.length := by simp only [List.length_cons] at len; omega
  have single2 : LastSingle xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons _ _ => exact single
  obtain ⟨ne, sig, half⟩ := cofactor_facts_495 bound odd abundant primitive hn3 hv5 hv11 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have h2_E : 2 ∣ ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) := by
    have h2_div : 2 ∣ divisorSum xs2 := two_dvd_divisorSum_of_lastSingle (by intro h; simp [h] at len2) tail2 single2
    have h2_sig : 2 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]; exact dvd_mul_of_dvd_right h2_div _
    exact Nat.dvd_sub h2_sig (dvd_mul_right 2 (b * q))
  have lu : xs2.length ≤ 12 := by
    by_contra! bad
    have h0 : 495 * pMin 13 13 ≤ b * q := by
      rw [ne]
      have h5p : 5 ≤ 5^v5 := Nat.le_self_pow (by omega) 5
      have h11p : 11 ≤ 11^v11 := Nat.le_self_pow (by omega) 11
      have hm_ge : 495 ≤ 9 * 5^v5 * 11^v11 := by
        have h1 : 45 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 h5p
        calc 495 = 45 * 11 := by decide
          _ ≤ 9 * 5^v5 * 11^v11 := Nat.mul_le_mul h1 h11p
      have hpm : pMin 13 13 ≤ number xs2 := (pMin_mono_length (by decide : 1 ≤ 13) (by omega)).trans (pMin_le tail2)
      exact Nat.mul_le_mul hm_ge hpm
    exact (by decide +kernel : ¬ 495 * pMin 13 13 < 10^21) (h0.trans_lt bound)
  have hprefix : Prefix 13 (9 * 5^v5 * 11^v11) (13 * powerSum 5 v5 * powerSum 11 v11) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h11 := h5.extend (j := v11) (by decide : 5 + 2 ≤ 11) (by decide)
    simpa only [one_mul, show (3 ^ 2 : ℕ) = 9 by decide, show powerSum 3 2 = 13 by decide] using h11
  have hmp : 0 < 9 * 5^v5 * 11^v11 := by positivity
  have hnlt_m : 9 * 5^v5 * 11^v11 * number xs2 < 10^21 := by rwa [← ne]
  have hab_m : 2 * (9 * 5^v5 * 11^v11 * number xs2) < 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs2 := by
    rwa [← ne, ← sig]
  have hprim_m : ∀ d ∈ (9 * 5^v5 * 11^v11 * number xs2).properDivisors, d.Deficient := by rwa [← ne]

  have hv5_1 : v5 = 1 := by omega
  have hv11_1 : v11 = 1 := by omega
  subst hv5_1; subst hv11_1
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs2
  · simp at len2
  have ⟨t13, _, tp, todd, ep, tl⟩ := tail2
  have h495_eq : 9 * 5^1 * 11^1 = 495 := by decide
  have h936_eq : 13 * powerSum 5 1 * powerSum 11 1 = 936 := by decide
  rw [h495_eq] at hnlt_m hab_m hprim_m ne
  rw [h936_eq] at hab_m sig
  have hys_gt1 : 1 < number ys := by
    cases ys with
    | nil => simp at len2
    | cons y ys' =>
      obtain ⟨by1, _, _, _, ey, tly⟩ := tl
      have : 1 < y.1 ^ y.2 := (show 1 < y.1 by omega).trans_le (Nat.le_self_pow ey.ne' _)
      rw [number_cons]
      exact this.trans_le (Nat.le_mul_of_pos_right _ (tail_pos tly))
  have ht19 : 19 ≤ t := by
    have h495t_lt : 495 * t < b * q := by
      rw [ne, number_cons]
      have ht_le : t ≤ t ^ e := Nat.le_self_pow ep.ne' t
      have h1 : 495 * t ≤ 495 * t ^ e := Nat.mul_le_mul_left 495 ht_le
      calc 495 * t ≤ 495 * t ^ e := h1
        _ = 495 * t ^ e * 1 := (mul_one _).symm
        _ < 495 * t ^ e * number ys := Nat.mul_lt_mul_of_pos_left hys_gt1 (by positivity)
        _ = 495 * (t ^ e * number ys) := by ring
    have h495t_dvd : 495 * t ∣ b * q := by
      rw [ne, number_cons, ← mul_assoc]; dsimp only
      have htd : t ∣ t ^ e := dvd_pow_self t ep.ne'
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left 495 htd) _
    have h495t_def : (495 * t).Deficient := primitive (495 * t) (Nat.mem_properDivisors.mpr ⟨h495t_dvd, h495t_lt⟩)
    have hne13 : t ≠ 13 := fun h => not_def_6435 (by simpa [h] using h495t_def)
    have hne15 : t ≠ 15 := fun h => by subst h; exact absurd tp (by decide)
    have hne17 : t ≠ 17 := fun h => not_def_8415 (by simpa [h] using h495t_def)
    obtain ⟨kt, hkt⟩ := todd
    omega
  have ht_lt : t < 152 := by
    have powLim := (Nat.mul_le_mul_left 495 (power_min tail2)).trans_lt hnlt_m
    have cup := ceiling_bound lu tp.pos powLim (single_upper tail2 hab_m (by decide) rfl).1
    have hceil : ceiling 495 (936 / (2 * 495 - 936) + 1 + 1) 12 = 152 := by decide +kernel
    rw [hceil] at cup; exact cup
  obtain ⟨hcov495, hle495, _⟩ := seed_to_cov seed495_pl.down
  have hbase495 : Scaled32 gaps495 495 := ⟨418, hle495, hcov495⟩
  have hsc_t : Scaled32 gaps495 (495 * t^e) :=
    lift_powers32 (dvd_refl _) (by decide) hbase495 tp (reserve_495_t tp ht19 (by omega) hcov495) e
  have hmp_t : 0 < 495 * t^e := by positivity
  have hpref_t : Prefix (t + 2) (495 * t^e) (936 * powerSum t e) := by
    have h0 : Prefix 13 495 936 := by simpa only [h495_eq, h936_eq] using hprefix
    exact h0.extend t13 tp
  have hfuel_t : 78000000000 ≤ 495 * t^e * 9^8 := by
    have htp : 19 ≤ t^e := ht19.trans (Nat.le_self_pow ep.ne' t)
    have h1 : 495 * 19 ≤ 495 * t^e := Nat.mul_le_mul_left 495 htp
    nlinarith [show (495 * 19 * 9^8 : ℕ) ≥ 78000000000 by decide]
  have hok_t : 495 * t^e < 78000000000 → boot495 8 (t + 2) (495 * t^e) (936 * powerSum t e) = true := by
    intro hlt
    have hv := range_sound cert_boot495 todd ht19 ht_lt
    simp only [scanStep495, Bool.or_eq_true] at hv
    have nt : ¬(!rough t) = true := by rw [rough_sound tp (by omega)]; decide
    exact powers_sound (by omega) ep (by decide) (by decide) hlt (hv.resolve_left nt)
  have hnlt_t : 495 * t^e * number ys < 10^21 := by rw [number_cons, ← mul_assoc] at hnlt_m; exact hnlt_m
  have hab_t : 2 * (495 * t^e * number ys) < 936 * powerSum t e * divisorSum ys := by
    simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using hab_m
  have hprim_t : ∀ d ∈ (495 * t^e * number ys).properDivisors, d.Deficient := by
    rw [number_cons, ← mul_assoc] at hprim_m; exact hprim_m
  have hne_t : b * q = 495 * t^e * number ys := by rw [number_cons, ← mul_assoc] at ne; exact ne
  obtain ⟨u, hu, hcov_n⟩ := scale_tail_495 hsc_t hmp_t hpref_t (by omega) tl (by simp only [List.length_cons] at lu; omega)
    hfuel_t hok_t hnlt_t hab_t hprim_t
  rw [← hne_t] at hu hcov_n
  have h3_E : 3 ∣ ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) := by
    have h3_sig : 3 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 936) _
    exact Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right three_n 2)
  have hng : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ∉ gaps495 := by
    intro hg
    simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases h2_E with ⟨k2, hk2⟩; rcases h3_E with ⟨k3, hk3⟩; omega
  exact hcov_n _ (by omega) hng

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro b q hv3 h5b hne5 h6 hn7b h11b hb5 hb11 hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b h11b hb5 hb11 hb hq largest bound odd abundant primitive three_n hgt4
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
