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


def boot2475 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 78000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 2475 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 78000000000 m s (boot2475 i (t+2)))

def bootStep2475 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 78000000000 m s (boot2475 i (t+2))

theorem boot2475_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 2475 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep2475 i m s) count start = true) :
    boot2475 (i + 1) b m s = true := by
  have hr : testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 78000000000 m s (boot2475 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot2475; rw [hpre, hr]; simp


def boot5445 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 78000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 5445 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 78000000000 m s (boot5445 i (t+2)))

def bootStep5445 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 78000000000 m s (boot5445 i (t+2))

theorem boot5445_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 5445 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep5445 i m s) count start = true) :
    boot5445 (i + 1) b m s = true := by
  have hr : testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 78000000000 m s (boot5445 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot5445; rw [hpre, hr]; simp

def scanBoot2475_11 (m s : ℕ) : Bool :=
  powers 11 78000000000 m s (boot2475 8 13)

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
          rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]
          ring
        rw [hm_eq, hs_eq] at hres
        exact hres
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
          simp only [Nat.add_sub_cancel]
          rw [powerSum_succ_mul p r, pow_succ]
          ring
    have he1 : e - 1 + 1 = e := by omega
    calc s * (p + 1) * p ^ (e - 1) + s * powerSum p (e - 1 - 1)
        = s * ((p + 1) * p ^ (e - 1) + powerSum p (e - 1 - 1)) := by ring
      _ = s * powerSum p (e - 1 + 1) := by rw [hkey (e - 1) h1]
      _ = s * powerSum p e := by rw [he1]
  rw [hm_eq, hs_eq] at hres
  exact hres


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

private def seed2475_pl : PLift (seedCheck32 gaps495 2475 22 79 2338 33 [1, 3, 5, 9, 11, 15, 25, 33] [45, 55, 75, 99, 165, 225, 275, 495, 825] [5, 11]) := ⟨by decide +kernel⟩
private def seed5445_pl : PLift (seedCheck32 gaps495 5445 22 99 4906 45 [1, 3, 5, 9, 11, 15, 33, 45] [55, 99, 121, 165, 363, 495, 605, 1089, 1815] [11]) := ⟨by decide +kernel⟩


theorem boot2475_bound {b m s i : ℕ} (ok : boot2475 i b m s = true) (df : s < 2 * m) (h : m < 78000000000) :
    2475 ≤ m ∧ (s + 144 ≤ 2 * m ∨ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot2475] at ok
  | succ i =>
    simp only [boot2475, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot2475_extend {b m s i t e : ℕ} (ok : boot2475 i b m s = true) (df : s < 2 * m)
    (h : m < 78000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 78000000000) :
    boot2475 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot2475] at ok
  | succ i =>
    simp only [boot2475, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 78000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width2475 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 78000000000 → boot2475 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 2475 ≤ m ∧ 6 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 2475 ≤ m := by
    by_cases h : m < 78000000000
    · exact (boot2475_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 78000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 6 t1))
    nlinarith only [big, x, nlt]
  rcases (boot2475_bound (ok h) df h).2 with bound | hceil
  · have d : 144 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 6 * t ≤ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 6 cup.le
    omega

theorem scale_tail_2475 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps495 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 78000000000 ≤ m * 9 ^ i) (ok : m < 78000000000 → boot2475 i b m s = true)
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
    have w := width2475 ok df fit len nlt ab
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
    have safe : m * t ^ e < 78000000000 → boot2475 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot2475_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim


theorem boot5445_bound {b m s i : ℕ} (ok : boot5445 i b m s = true) (df : s < 2 * m) (h : m < 78000000000) :
    5445 ≤ m ∧ (s + 144 ≤ 2 * m ∨ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot5445] at ok
  | succ i =>
    simp only [boot5445, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot5445_extend {b m s i t e : ℕ} (ok : boot5445 i b m s = true) (df : s < 2 * m)
    (h : m < 78000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 78000000000) :
    boot5445 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot5445] at ok
  | succ i =>
    simp only [boot5445, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 78000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width5445 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 78000000000 → boot5445 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 5445 ≤ m ∧ 6 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 5445 ≤ m := by
    by_cases h : m < 78000000000
    · exact (boot5445_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 78000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 6 t1))
    nlinarith only [big, x, nlt]
  rcases (boot5445_bound (ok h) df h).2 with bound | hceil
  · have d : 144 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 6 * t ≤ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 6 cup.le
    omega

theorem scale_tail_5445 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps495 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 78000000000 ≤ m * 9 ^ i) (ok : m < 78000000000 → boot5445 i b m s = true)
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
    have w := width5445 ok df fit len nlt ab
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
    have safe : m * t ^ e < 78000000000 → boot5445 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot5445_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_1_pl : PLift (testOdd (bootStep2475 7 2475 4836) 17 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_1 : testOdd (bootStep2475 7 2475 4836) 17 13 = true := c2475_sub_5_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_6_pl : PLift (testOdd (bootStep2475 6 116325 232128) 249 49 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_6 : testOdd (bootStep2475 6 116325 232128) 249 49 = true := c2475_sub_5_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_7_pl : PLift (testOdd (bootStep2475 6 116325 232128) 157 547 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_7 : testOdd (bootStep2475 6 116325 232128) 157 547 = true := c2475_sub_5_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_8_pl : PLift (testOdd (bootStep2475 6 116325 232128) 462 861 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_8 : testOdd (bootStep2475 6 116325 232128) 462 861 = true := c2475_sub_5_bo_8_pl.down
theorem c2475_sub_5_bc_9 : testOdd (bootStep2475 6 116325 232128) 406 49 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_6 c2475_sub_5_bo_7
theorem c2475_sub_5_bc_10 : testOdd (bootStep2475 6 116325 232128) 868 49 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_9 c2475_sub_5_bo_8
theorem c2475_sub_5_eb_5 : boot2475 7 49 116325 232128 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_10
theorem c2475_sub_5_bh1_4 : (Nat.ble 78000000000 116325 || (boot2475 7 (47+2)) 116325 232128) = true := or_right_true c2475_sub_5_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_11_pl : PLift (powLoop 47 78000000000 (boot2475 7 (47+2)) 29 116325 232128 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_11 : powLoop 47 78000000000 (boot2475 7 (47+2)) 29 116325 232128 4836 = true := c2475_sub_5_bh2_11_pl.down
theorem c2475_sub_5_bp47_3 : powLoop 47 78000000000 (boot2475 7 (47+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_4 c2475_sub_5_bh2_11
theorem c2475_sub_5_bo_2 : testOdd (bootStep2475 7 2475 4836) 1 47 = true := testOdd_one (or_right_true c2475_sub_5_bp47_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_16_pl : PLift (testOdd (bootStep2475 6 121275 241800) 166 51 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_16 : testOdd (bootStep2475 6 121275 241800) 166 51 = true := c2475_sub_5_bo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_17_pl : PLift (testOdd (bootStep2475 6 121275 241800) 39 383 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_17 : testOdd (bootStep2475 6 121275 241800) 39 383 = true := c2475_sub_5_bo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_18_pl : PLift (testOdd (bootStep2475 6 121275 241800) 69 461 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_18 : testOdd (bootStep2475 6 121275 241800) 69 461 = true := c2475_sub_5_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_19_pl : PLift (testOdd (bootStep2475 6 121275 241800) 511 599 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_19 : testOdd (bootStep2475 6 121275 241800) 511 599 = true := c2475_sub_5_bo_19_pl.down
theorem c2475_sub_5_bc_20 : testOdd (bootStep2475 6 121275 241800) 205 51 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_16 c2475_sub_5_bo_17
theorem c2475_sub_5_bc_21 : testOdd (bootStep2475 6 121275 241800) 274 51 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_20 c2475_sub_5_bo_18
theorem c2475_sub_5_bc_22 : testOdd (bootStep2475 6 121275 241800) 785 51 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_21 c2475_sub_5_bo_19
theorem c2475_sub_5_eb_15 : boot2475 7 51 121275 241800 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_22
theorem c2475_sub_5_bh1_14 : (Nat.ble 78000000000 121275 || (boot2475 7 (49+2)) 121275 241800) = true := or_right_true c2475_sub_5_eb_15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_23_pl : PLift (powLoop 49 78000000000 (boot2475 7 (49+2)) 29 121275 241800 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_23 : powLoop 49 78000000000 (boot2475 7 (49+2)) 29 121275 241800 4836 = true := c2475_sub_5_bh2_23_pl.down
theorem c2475_sub_5_bp49_13 : powLoop 49 78000000000 (boot2475 7 (49+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_14 c2475_sub_5_bh2_23
theorem c2475_sub_5_bo_12 : testOdd (bootStep2475 7 2475 4836) 1 49 = true := testOdd_one (or_right_true c2475_sub_5_bp49_13)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_24_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 51 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_24 : testOdd (bootStep2475 7 2475 4836) 1 51 = true := c2475_sub_5_bo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_29_pl : PLift (testOdd (bootStep2475 6 131175 261144) 98 55 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_29 : testOdd (bootStep2475 6 131175 261144) 98 55 = true := c2475_sub_5_bo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_30_pl : PLift (testOdd (bootStep2475 6 131175 261144) 16 251 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_30 : testOdd (bootStep2475 6 131175 261144) 16 251 = true := c2475_sub_5_bo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_31_pl : PLift (testOdd (bootStep2475 6 131175 261144) 33 283 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_31 : testOdd (bootStep2475 6 131175 261144) 33 283 = true := c2475_sub_5_bo_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_32_pl : PLift (testOdd (bootStep2475 6 131175 261144) 36 349 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_32 : testOdd (bootStep2475 6 131175 261144) 36 349 = true := c2475_sub_5_bo_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_33_pl : PLift (testOdd (bootStep2475 6 131175 261144) 60 421 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_33 : testOdd (bootStep2475 6 131175 261144) 60 421 = true := c2475_sub_5_bo_33_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_34_pl : PLift (testOdd (bootStep2475 6 131175 261144) 275 541 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_34 : testOdd (bootStep2475 6 131175 261144) 275 541 = true := c2475_sub_5_bo_34_pl.down
theorem c2475_sub_5_bc_35 : testOdd (bootStep2475 6 131175 261144) 114 55 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_29 c2475_sub_5_bo_30
theorem c2475_sub_5_bc_36 : testOdd (bootStep2475 6 131175 261144) 147 55 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_35 c2475_sub_5_bo_31
theorem c2475_sub_5_bc_37 : testOdd (bootStep2475 6 131175 261144) 183 55 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_36 c2475_sub_5_bo_32
theorem c2475_sub_5_bc_38 : testOdd (bootStep2475 6 131175 261144) 243 55 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_37 c2475_sub_5_bo_33
theorem c2475_sub_5_bc_39 : testOdd (bootStep2475 6 131175 261144) 518 55 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_38 c2475_sub_5_bo_34
theorem c2475_sub_5_eb_28 : boot2475 7 55 131175 261144 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_39
theorem c2475_sub_5_bh1_27 : (Nat.ble 78000000000 131175 || (boot2475 7 (53+2)) 131175 261144) = true := or_right_true c2475_sub_5_eb_28
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_40_pl : PLift (powLoop 53 78000000000 (boot2475 7 (53+2)) 29 131175 261144 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_40 : powLoop 53 78000000000 (boot2475 7 (53+2)) 29 131175 261144 4836 = true := c2475_sub_5_bh2_40_pl.down
theorem c2475_sub_5_bp53_26 : powLoop 53 78000000000 (boot2475 7 (53+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_27 c2475_sub_5_bh2_40
theorem c2475_sub_5_bo_25 : testOdd (bootStep2475 7 2475 4836) 1 53 = true := testOdd_one (or_right_true c2475_sub_5_bp53_26)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_41_pl : PLift (testOdd (bootStep2475 7 2475 4836) 2 55 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_41 : testOdd (bootStep2475 7 2475 4836) 2 55 = true := c2475_sub_5_bo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_46_pl : PLift (testOdd (bootStep2475 6 146025 290160) 60 61 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_46 : testOdd (bootStep2475 6 146025 290160) 60 61 = true := c2475_sub_5_bo_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_47_pl : PLift (testOdd (bootStep2475 6 146025 290160) 21 181 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_47 : testOdd (bootStep2475 6 146025 290160) 21 181 = true := c2475_sub_5_bo_47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_48_pl : PLift (testOdd (bootStep2475 6 146025 290160) 24 223 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_48 : testOdd (bootStep2475 6 146025 290160) 24 223 = true := c2475_sub_5_bo_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_49_pl : PLift (testOdd (bootStep2475 6 146025 290160) 50 271 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_49 : testOdd (bootStep2475 6 146025 290160) 50 271 = true := c2475_sub_5_bo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_50_pl : PLift (testOdd (bootStep2475 6 146025 290160) 93 371 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_50 : testOdd (bootStep2475 6 146025 290160) 93 371 = true := c2475_sub_5_bo_50_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_51_pl : PLift (testOdd (bootStep2475 6 146025 290160) 109 557 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_51 : testOdd (bootStep2475 6 146025 290160) 109 557 = true := c2475_sub_5_bo_51_pl.down
theorem c2475_sub_5_bc_52 : testOdd (bootStep2475 6 146025 290160) 81 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_46 c2475_sub_5_bo_47
theorem c2475_sub_5_bc_53 : testOdd (bootStep2475 6 146025 290160) 105 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_52 c2475_sub_5_bo_48
theorem c2475_sub_5_bc_54 : testOdd (bootStep2475 6 146025 290160) 155 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_53 c2475_sub_5_bo_49
theorem c2475_sub_5_bc_55 : testOdd (bootStep2475 6 146025 290160) 248 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_54 c2475_sub_5_bo_50
theorem c2475_sub_5_bc_56 : testOdd (bootStep2475 6 146025 290160) 357 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_55 c2475_sub_5_bo_51
theorem c2475_sub_5_eb_45 : boot2475 7 61 146025 290160 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_56
theorem c2475_sub_5_bh1_44 : (Nat.ble 78000000000 146025 || (boot2475 7 (59+2)) 146025 290160) = true := or_right_true c2475_sub_5_eb_45
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_57_pl : PLift (powLoop 59 78000000000 (boot2475 7 (59+2)) 29 146025 290160 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_57 : powLoop 59 78000000000 (boot2475 7 (59+2)) 29 146025 290160 4836 = true := c2475_sub_5_bh2_57_pl.down
theorem c2475_sub_5_bp59_43 : powLoop 59 78000000000 (boot2475 7 (59+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_44 c2475_sub_5_bh2_57
theorem c2475_sub_5_bo_42 : testOdd (bootStep2475 7 2475 4836) 1 59 = true := testOdd_one (or_right_true c2475_sub_5_bp59_43)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_62_pl : PLift (testOdd (bootStep2475 6 150975 299832) 55 63 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_62 : testOdd (bootStep2475 6 150975 299832) 55 63 = true := c2475_sub_5_bo_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_63_pl : PLift (testOdd (bootStep2475 6 150975 299832) 19 173 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_63 : testOdd (bootStep2475 6 150975 299832) 19 173 = true := c2475_sub_5_bo_63_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_64_pl : PLift (testOdd (bootStep2475 6 150975 299832) 33 211 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_64 : testOdd (bootStep2475 6 150975 299832) 33 211 = true := c2475_sub_5_bo_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_65_pl : PLift (testOdd (bootStep2475 6 150975 299832) 66 277 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_65 : testOdd (bootStep2475 6 150975 299832) 66 277 = true := c2475_sub_5_bo_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_66_pl : PLift (testOdd (bootStep2475 6 150975 299832) 153 409 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_66 : testOdd (bootStep2475 6 150975 299832) 153 409 = true := c2475_sub_5_bo_66_pl.down
theorem c2475_sub_5_bc_67 : testOdd (bootStep2475 6 150975 299832) 74 63 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_62 c2475_sub_5_bo_63
theorem c2475_sub_5_bc_68 : testOdd (bootStep2475 6 150975 299832) 107 63 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_67 c2475_sub_5_bo_64
theorem c2475_sub_5_bc_69 : testOdd (bootStep2475 6 150975 299832) 173 63 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_68 c2475_sub_5_bo_65
theorem c2475_sub_5_bc_70 : testOdd (bootStep2475 6 150975 299832) 326 63 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_69 c2475_sub_5_bo_66
theorem c2475_sub_5_eb_61 : boot2475 7 63 150975 299832 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_70
theorem c2475_sub_5_bh1_60 : (Nat.ble 78000000000 150975 || (boot2475 7 (61+2)) 150975 299832) = true := or_right_true c2475_sub_5_eb_61
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_71_pl : PLift (powLoop 61 78000000000 (boot2475 7 (61+2)) 29 150975 299832 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_71 : powLoop 61 78000000000 (boot2475 7 (61+2)) 29 150975 299832 4836 = true := c2475_sub_5_bh2_71_pl.down
theorem c2475_sub_5_bp61_59 : powLoop 61 78000000000 (boot2475 7 (61+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_60 c2475_sub_5_bh2_71
theorem c2475_sub_5_bo_58 : testOdd (bootStep2475 7 2475 4836) 1 61 = true := testOdd_one (or_right_true c2475_sub_5_bp61_59)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_72_pl : PLift (testOdd (bootStep2475 7 2475 4836) 2 63 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_72 : testOdd (bootStep2475 7 2475 4836) 2 63 = true := c2475_sub_5_bo_72_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_77_pl : PLift (testOdd (bootStep2475 6 165825 328848) 41 69 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_77 : testOdd (bootStep2475 6 165825 328848) 41 69 = true := c2475_sub_5_bo_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_78_pl : PLift (testOdd (bootStep2475 6 165825 328848) 30 151 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_78 : testOdd (bootStep2475 6 165825 328848) 30 151 = true := c2475_sub_5_bo_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_79_pl : PLift (testOdd (bootStep2475 6 165825 328848) 71 211 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_79 : testOdd (bootStep2475 6 165825 328848) 71 211 = true := c2475_sub_5_bo_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_80_pl : PLift (testOdd (bootStep2475 6 165825 328848) 121 353 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_80 : testOdd (bootStep2475 6 165825 328848) 121 353 = true := c2475_sub_5_bo_80_pl.down
theorem c2475_sub_5_bc_81 : testOdd (bootStep2475 6 165825 328848) 71 69 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_77 c2475_sub_5_bo_78
theorem c2475_sub_5_bc_82 : testOdd (bootStep2475 6 165825 328848) 142 69 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_81 c2475_sub_5_bo_79
theorem c2475_sub_5_bc_83 : testOdd (bootStep2475 6 165825 328848) 263 69 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_82 c2475_sub_5_bo_80
theorem c2475_sub_5_eb_76 : boot2475 7 69 165825 328848 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_83
theorem c2475_sub_5_bh1_75 : (Nat.ble 78000000000 165825 || (boot2475 7 (67+2)) 165825 328848) = true := or_right_true c2475_sub_5_eb_76
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_84_pl : PLift (powLoop 67 78000000000 (boot2475 7 (67+2)) 29 165825 328848 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_84 : powLoop 67 78000000000 (boot2475 7 (67+2)) 29 165825 328848 4836 = true := c2475_sub_5_bh2_84_pl.down
theorem c2475_sub_5_bp67_74 : powLoop 67 78000000000 (boot2475 7 (67+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_75 c2475_sub_5_bh2_84
theorem c2475_sub_5_bo_73 : testOdd (bootStep2475 7 2475 4836) 1 67 = true := testOdd_one (or_right_true c2475_sub_5_bp67_74)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_85_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 69 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_85 : testOdd (bootStep2475 7 2475 4836) 1 69 = true := c2475_sub_5_bo_85_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_90_pl : PLift (testOdd (bootStep2475 6 175725 348192) 29 73 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_90 : testOdd (bootStep2475 6 175725 348192) 29 73 = true := c2475_sub_5_bo_90_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_91_pl : PLift (testOdd (bootStep2475 6 175725 348192) 30 131 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_91 : testOdd (bootStep2475 6 175725 348192) 30 131 = true := c2475_sub_5_bo_91_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_92_pl : PLift (testOdd (bootStep2475 6 175725 348192) 79 191 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_92 : testOdd (bootStep2475 6 175725 348192) 79 191 = true := c2475_sub_5_bo_92_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_93_pl : PLift (testOdd (bootStep2475 6 175725 348192) 96 349 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_93 : testOdd (bootStep2475 6 175725 348192) 96 349 = true := c2475_sub_5_bo_93_pl.down
theorem c2475_sub_5_bc_94 : testOdd (bootStep2475 6 175725 348192) 59 73 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_90 c2475_sub_5_bo_91
theorem c2475_sub_5_bc_95 : testOdd (bootStep2475 6 175725 348192) 138 73 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_94 c2475_sub_5_bo_92
theorem c2475_sub_5_bc_96 : testOdd (bootStep2475 6 175725 348192) 234 73 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_95 c2475_sub_5_bo_93
theorem c2475_sub_5_eb_89 : boot2475 7 73 175725 348192 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_96
theorem c2475_sub_5_bh1_88 : (Nat.ble 78000000000 175725 || (boot2475 7 (71+2)) 175725 348192) = true := or_right_true c2475_sub_5_eb_89
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_97_pl : PLift (powLoop 71 78000000000 (boot2475 7 (71+2)) 29 175725 348192 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_97 : powLoop 71 78000000000 (boot2475 7 (71+2)) 29 175725 348192 4836 = true := c2475_sub_5_bh2_97_pl.down
theorem c2475_sub_5_bp71_87 : powLoop 71 78000000000 (boot2475 7 (71+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_88 c2475_sub_5_bh2_97
theorem c2475_sub_5_bo_86 : testOdd (bootStep2475 7 2475 4836) 1 71 = true := testOdd_one (or_right_true c2475_sub_5_bp71_87)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_102_pl : PLift (testOdd (bootStep2475 6 180675 357864) 26 75 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_102 : testOdd (bootStep2475 6 180675 357864) 26 75 = true := c2475_sub_5_bo_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_103_pl : PLift (testOdd (bootStep2475 6 180675 357864) 27 127 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_103 : testOdd (bootStep2475 6 180675 357864) 27 127 = true := c2475_sub_5_bo_103_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_104_pl : PLift (testOdd (bootStep2475 6 180675 357864) 86 181 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_104 : testOdd (bootStep2475 6 180675 357864) 86 181 = true := c2475_sub_5_bo_104_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_105_pl : PLift (testOdd (bootStep2475 6 180675 357864) 84 353 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_105 : testOdd (bootStep2475 6 180675 357864) 84 353 = true := c2475_sub_5_bo_105_pl.down
theorem c2475_sub_5_bc_106 : testOdd (bootStep2475 6 180675 357864) 53 75 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_102 c2475_sub_5_bo_103
theorem c2475_sub_5_bc_107 : testOdd (bootStep2475 6 180675 357864) 139 75 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_106 c2475_sub_5_bo_104
theorem c2475_sub_5_bc_108 : testOdd (bootStep2475 6 180675 357864) 223 75 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_107 c2475_sub_5_bo_105
theorem c2475_sub_5_eb_101 : boot2475 7 75 180675 357864 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_108
theorem c2475_sub_5_bh1_100 : (Nat.ble 78000000000 180675 || (boot2475 7 (73+2)) 180675 357864) = true := or_right_true c2475_sub_5_eb_101
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_109_pl : PLift (powLoop 73 78000000000 (boot2475 7 (73+2)) 29 180675 357864 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_109 : powLoop 73 78000000000 (boot2475 7 (73+2)) 29 180675 357864 4836 = true := c2475_sub_5_bh2_109_pl.down
theorem c2475_sub_5_bp73_99 : powLoop 73 78000000000 (boot2475 7 (73+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_100 c2475_sub_5_bh2_109
theorem c2475_sub_5_bo_98 : testOdd (bootStep2475 7 2475 4836) 1 73 = true := testOdd_one (or_right_true c2475_sub_5_bp73_99)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_110_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 75 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_110 : testOdd (bootStep2475 7 2475 4836) 1 75 = true := c2475_sub_5_bo_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_115_pl : PLift (testOdd (bootStep2475 6 190575 377208) 15 79 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_115 : testOdd (bootStep2475 6 190575 377208) 15 79 = true := c2475_sub_5_bo_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_116_pl : PLift (testOdd (bootStep2475 6 190575 377208) 29 109 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_116 : testOdd (bootStep2475 6 190575 377208) 29 109 = true := c2475_sub_5_bo_116_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_117_pl : PLift (testOdd (bootStep2475 6 190575 377208) 96 167 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_117 : testOdd (bootStep2475 6 190575 377208) 96 167 = true := c2475_sub_5_bo_117_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_118_pl : PLift (testOdd (bootStep2475 6 190575 377208) 63 359 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_118 : testOdd (bootStep2475 6 190575 377208) 63 359 = true := c2475_sub_5_bo_118_pl.down
theorem c2475_sub_5_bc_119 : testOdd (bootStep2475 6 190575 377208) 44 79 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_115 c2475_sub_5_bo_116
theorem c2475_sub_5_bc_120 : testOdd (bootStep2475 6 190575 377208) 140 79 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_119 c2475_sub_5_bo_117
theorem c2475_sub_5_bc_121 : testOdd (bootStep2475 6 190575 377208) 203 79 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_120 c2475_sub_5_bo_118
theorem c2475_sub_5_eb_114 : boot2475 7 79 190575 377208 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_121
theorem c2475_sub_5_bh1_113 : (Nat.ble 78000000000 190575 || (boot2475 7 (77+2)) 190575 377208) = true := or_right_true c2475_sub_5_eb_114
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_122_pl : PLift (powLoop 77 78000000000 (boot2475 7 (77+2)) 29 190575 377208 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_122 : powLoop 77 78000000000 (boot2475 7 (77+2)) 29 190575 377208 4836 = true := c2475_sub_5_bh2_122_pl.down
theorem c2475_sub_5_bp77_112 : powLoop 77 78000000000 (boot2475 7 (77+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_113 c2475_sub_5_bh2_122
theorem c2475_sub_5_bo_111 : testOdd (bootStep2475 7 2475 4836) 1 77 = true := testOdd_one (or_right_true c2475_sub_5_bp77_112)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_127_pl : PLift (testOdd (bootStep2475 6 195525 386880) 16 81 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_127 : testOdd (bootStep2475 6 195525 386880) 16 81 = true := c2475_sub_5_bo_127_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_128_pl : PLift (testOdd (bootStep2475 6 195525 386880) 43 113 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_128 : testOdd (bootStep2475 6 195525 386880) 43 113 = true := c2475_sub_5_bo_128_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_129_pl : PLift (testOdd (bootStep2475 6 195525 386880) 136 199 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_129 : testOdd (bootStep2475 6 195525 386880) 136 199 = true := c2475_sub_5_bo_129_pl.down
theorem c2475_sub_5_bc_130 : testOdd (bootStep2475 6 195525 386880) 59 81 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_127 c2475_sub_5_bo_128
theorem c2475_sub_5_bc_131 : testOdd (bootStep2475 6 195525 386880) 195 81 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_130 c2475_sub_5_bo_129
theorem c2475_sub_5_eb_126 : boot2475 7 81 195525 386880 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_131
theorem c2475_sub_5_bh1_125 : (Nat.ble 78000000000 195525 || (boot2475 7 (79+2)) 195525 386880) = true := or_right_true c2475_sub_5_eb_126
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_132_pl : PLift (powLoop 79 78000000000 (boot2475 7 (79+2)) 29 195525 386880 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_132 : powLoop 79 78000000000 (boot2475 7 (79+2)) 29 195525 386880 4836 = true := c2475_sub_5_bh2_132_pl.down
theorem c2475_sub_5_bp79_124 : powLoop 79 78000000000 (boot2475 7 (79+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_125 c2475_sub_5_bh2_132
theorem c2475_sub_5_bo_123 : testOdd (bootStep2475 7 2475 4836) 1 79 = true := testOdd_one (or_right_true c2475_sub_5_bp79_124)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_133_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 81 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_133 : testOdd (bootStep2475 7 2475 4836) 1 81 = true := c2475_sub_5_bo_133_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_138_pl : PLift (testOdd (bootStep2475 6 205425 406224) 9 85 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_138 : testOdd (bootStep2475 6 205425 406224) 9 85 = true := c2475_sub_5_bo_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_139_pl : PLift (testOdd (bootStep2475 6 205425 406224) 32 103 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_139 : testOdd (bootStep2475 6 205425 406224) 32 103 = true := c2475_sub_5_bo_139_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_140_pl : PLift (testOdd (bootStep2475 6 205425 406224) 139 167 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_140 : testOdd (bootStep2475 6 205425 406224) 139 167 = true := c2475_sub_5_bo_140_pl.down
theorem c2475_sub_5_bc_141 : testOdd (bootStep2475 6 205425 406224) 41 85 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_138 c2475_sub_5_bo_139
theorem c2475_sub_5_bc_142 : testOdd (bootStep2475 6 205425 406224) 180 85 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_141 c2475_sub_5_bo_140
theorem c2475_sub_5_eb_137 : boot2475 7 85 205425 406224 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_142
theorem c2475_sub_5_bh1_136 : (Nat.ble 78000000000 205425 || (boot2475 7 (83+2)) 205425 406224) = true := or_right_true c2475_sub_5_eb_137
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_143_pl : PLift (powLoop 83 78000000000 (boot2475 7 (83+2)) 29 205425 406224 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_143 : powLoop 83 78000000000 (boot2475 7 (83+2)) 29 205425 406224 4836 = true := c2475_sub_5_bh2_143_pl.down
theorem c2475_sub_5_bp83_135 : powLoop 83 78000000000 (boot2475 7 (83+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_136 c2475_sub_5_bh2_143
theorem c2475_sub_5_bo_134 : testOdd (bootStep2475 7 2475 4836) 1 83 = true := testOdd_one (or_right_true c2475_sub_5_bp83_135)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_144_pl : PLift (testOdd (bootStep2475 7 2475 4836) 2 85 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_144 : testOdd (bootStep2475 7 2475 4836) 2 85 = true := c2475_sub_5_bo_144_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_149_pl : PLift (testOdd (bootStep2475 6 220275 435240) 24 91 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_149 : testOdd (bootStep2475 6 220275 435240) 24 91 = true := c2475_sub_5_bo_149_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_150_pl : PLift (testOdd (bootStep2475 6 220275 435240) 138 139 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_150 : testOdd (bootStep2475 6 220275 435240) 138 139 = true := c2475_sub_5_bo_150_pl.down
theorem c2475_sub_5_bc_151 : testOdd (bootStep2475 6 220275 435240) 162 91 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_149 c2475_sub_5_bo_150
theorem c2475_sub_5_eb_148 : boot2475 7 91 220275 435240 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_151
theorem c2475_sub_5_bh1_147 : (Nat.ble 78000000000 220275 || (boot2475 7 (89+2)) 220275 435240) = true := or_right_true c2475_sub_5_eb_148
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_152_pl : PLift (powLoop 89 78000000000 (boot2475 7 (89+2)) 29 220275 435240 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_152 : powLoop 89 78000000000 (boot2475 7 (89+2)) 29 220275 435240 4836 = true := c2475_sub_5_bh2_152_pl.down
theorem c2475_sub_5_bp89_146 : powLoop 89 78000000000 (boot2475 7 (89+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_147 c2475_sub_5_bh2_152
theorem c2475_sub_5_bo_145 : testOdd (bootStep2475 7 2475 4836) 1 89 = true := testOdd_one (or_right_true c2475_sub_5_bp89_146)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_157_pl : PLift (testOdd (bootStep2475 6 225225 444912) 40 93 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_157 : testOdd (bootStep2475 6 225225 444912) 40 93 = true := c2475_sub_5_bo_157_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_158_pl : PLift (testOdd (bootStep2475 6 225225 444912) 119 173 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_158 : testOdd (bootStep2475 6 225225 444912) 119 173 = true := c2475_sub_5_bo_158_pl.down
theorem c2475_sub_5_bc_159 : testOdd (bootStep2475 6 225225 444912) 159 93 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_157 c2475_sub_5_bo_158
theorem c2475_sub_5_eb_156 : boot2475 7 93 225225 444912 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_159
theorem c2475_sub_5_bh1_155 : (Nat.ble 78000000000 225225 || (boot2475 7 (91+2)) 225225 444912) = true := or_right_true c2475_sub_5_eb_156
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_160_pl : PLift (powLoop 91 78000000000 (boot2475 7 (91+2)) 29 225225 444912 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_160 : powLoop 91 78000000000 (boot2475 7 (91+2)) 29 225225 444912 4836 = true := c2475_sub_5_bh2_160_pl.down
theorem c2475_sub_5_bp91_154 : powLoop 91 78000000000 (boot2475 7 (91+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_155 c2475_sub_5_bh2_160
theorem c2475_sub_5_bo_153 : testOdd (bootStep2475 7 2475 4836) 1 91 = true := testOdd_one (or_right_true c2475_sub_5_bp91_154)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_161_pl : PLift (testOdd (bootStep2475 7 2475 4836) 2 93 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_161 : testOdd (bootStep2475 7 2475 4836) 2 93 = true := c2475_sub_5_bo_161_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_166_pl : PLift (testOdd (bootStep2475 6 240075 473928) 67 99 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_166 : testOdd (bootStep2475 6 240075 473928) 67 99 = true := c2475_sub_5_bo_166_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_167_pl : PLift (testOdd (bootStep2475 6 240075 473928) 118 233 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_167 : testOdd (bootStep2475 6 240075 473928) 118 233 = true := c2475_sub_5_bo_167_pl.down
theorem c2475_sub_5_bc_168 : testOdd (bootStep2475 6 240075 473928) 185 99 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_166 c2475_sub_5_bo_167
theorem c2475_sub_5_eb_165 : boot2475 7 99 240075 473928 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_168
theorem c2475_sub_5_bh1_164 : (Nat.ble 78000000000 240075 || (boot2475 7 (97+2)) 240075 473928) = true := or_right_true c2475_sub_5_eb_165
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_169_pl : PLift (powLoop 97 78000000000 (boot2475 7 (97+2)) 29 240075 473928 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_169 : powLoop 97 78000000000 (boot2475 7 (97+2)) 29 240075 473928 4836 = true := c2475_sub_5_bh2_169_pl.down
theorem c2475_sub_5_bp97_163 : powLoop 97 78000000000 (boot2475 7 (97+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_164 c2475_sub_5_bh2_169
theorem c2475_sub_5_bo_162 : testOdd (bootStep2475 7 2475 4836) 1 97 = true := testOdd_one (or_right_true c2475_sub_5_bp97_163)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_170_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 99 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_170 : testOdd (bootStep2475 7 2475 4836) 1 99 = true := c2475_sub_5_bo_170_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_175_pl : PLift (testOdd (bootStep2475 6 249975 493272) 84 103 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_175 : testOdd (bootStep2475 6 249975 493272) 84 103 = true := c2475_sub_5_bo_175_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_176_pl : PLift (testOdd (bootStep2475 6 249975 493272) 90 271 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_176 : testOdd (bootStep2475 6 249975 493272) 90 271 = true := c2475_sub_5_bo_176_pl.down
theorem c2475_sub_5_bc_177 : testOdd (bootStep2475 6 249975 493272) 174 103 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_175 c2475_sub_5_bo_176
theorem c2475_sub_5_eb_174 : boot2475 7 103 249975 493272 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_177
theorem c2475_sub_5_bh1_173 : (Nat.ble 78000000000 249975 || (boot2475 7 (101+2)) 249975 493272) = true := or_right_true c2475_sub_5_eb_174
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_178_pl : PLift (powLoop 101 78000000000 (boot2475 7 (101+2)) 29 249975 493272 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_178 : powLoop 101 78000000000 (boot2475 7 (101+2)) 29 249975 493272 4836 = true := c2475_sub_5_bh2_178_pl.down
theorem c2475_sub_5_bp101_172 : powLoop 101 78000000000 (boot2475 7 (101+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_173 c2475_sub_5_bh2_178
theorem c2475_sub_5_bo_171 : testOdd (bootStep2475 7 2475 4836) 1 101 = true := testOdd_one (or_right_true c2475_sub_5_bp101_172)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_183_pl : PLift (testOdd (bootStep2475 6 254925 502944) 97 105 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_183 : testOdd (bootStep2475 6 254925 502944) 97 105 = true := c2475_sub_5_bo_183_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_184_pl : PLift (testOdd (bootStep2475 6 254925 502944) 73 299 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_184 : testOdd (bootStep2475 6 254925 502944) 73 299 = true := c2475_sub_5_bo_184_pl.down
theorem c2475_sub_5_bc_185 : testOdd (bootStep2475 6 254925 502944) 170 105 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_183 c2475_sub_5_bo_184
theorem c2475_sub_5_eb_182 : boot2475 7 105 254925 502944 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_185
theorem c2475_sub_5_bh1_181 : (Nat.ble 78000000000 254925 || (boot2475 7 (103+2)) 254925 502944) = true := or_right_true c2475_sub_5_eb_182
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_186_pl : PLift (powLoop 103 78000000000 (boot2475 7 (103+2)) 29 254925 502944 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_186 : powLoop 103 78000000000 (boot2475 7 (103+2)) 29 254925 502944 4836 = true := c2475_sub_5_bh2_186_pl.down
theorem c2475_sub_5_bp103_180 : powLoop 103 78000000000 (boot2475 7 (103+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_181 c2475_sub_5_bh2_186
theorem c2475_sub_5_bo_179 : testOdd (bootStep2475 7 2475 4836) 1 103 = true := testOdd_one (or_right_true c2475_sub_5_bp103_180)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_187_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 105 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_187 : testOdd (bootStep2475 7 2475 4836) 1 105 = true := c2475_sub_5_bo_187_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_192_pl : PLift (testOdd (bootStep2475 6 264825 522288) 120 109 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_192 : testOdd (bootStep2475 6 264825 522288) 120 109 = true := c2475_sub_5_bo_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_193_pl : PLift (testOdd (bootStep2475 6 264825 522288) 42 349 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_193 : testOdd (bootStep2475 6 264825 522288) 42 349 = true := c2475_sub_5_bo_193_pl.down
theorem c2475_sub_5_bc_194 : testOdd (bootStep2475 6 264825 522288) 162 109 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_192 c2475_sub_5_bo_193
theorem c2475_sub_5_eb_191 : boot2475 7 109 264825 522288 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_194
theorem c2475_sub_5_bh1_190 : (Nat.ble 78000000000 264825 || (boot2475 7 (107+2)) 264825 522288) = true := or_right_true c2475_sub_5_eb_191
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bh2_195_pl : PLift (powLoop 107 78000000000 (boot2475 7 (107+2)) 29 264825 522288 4836 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bh2_195 : powLoop 107 78000000000 (boot2475 7 (107+2)) 29 264825 522288 4836 = true := c2475_sub_5_bh2_195_pl.down
theorem c2475_sub_5_bp107_189 : powLoop 107 78000000000 (boot2475 7 (107+2)) 30 2475 4836 4836 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_5_bh1_190 c2475_sub_5_bh2_195
theorem c2475_sub_5_bo_188 : testOdd (bootStep2475 7 2475 4836) 1 107 = true := testOdd_one (or_right_true c2475_sub_5_bp107_189)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_196_pl : PLift (testOdd (bootStep2475 7 2475 4836) 2 109 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_196 : testOdd (bootStep2475 7 2475 4836) 2 109 = true := c2475_sub_5_bo_196_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_197_pl : PLift (testOdd (bootStep2475 7 2475 4836) 7 113 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_197 : testOdd (bootStep2475 7 2475 4836) 7 113 = true := c2475_sub_5_bo_197_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_198_pl : PLift (testOdd (bootStep2475 7 2475 4836) 2 127 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_198 : testOdd (bootStep2475 7 2475 4836) 2 127 = true := c2475_sub_5_bo_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_199_pl : PLift (testOdd (bootStep2475 7 2475 4836) 3 131 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_199 : testOdd (bootStep2475 7 2475 4836) 3 131 = true := c2475_sub_5_bo_199_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_200_pl : PLift (testOdd (bootStep2475 7 2475 4836) 1 137 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_200 : testOdd (bootStep2475 7 2475 4836) 1 137 = true := c2475_sub_5_bo_200_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_201_pl : PLift (testOdd (bootStep2475 7 2475 4836) 5 139 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_201 : testOdd (bootStep2475 7 2475 4836) 5 139 = true := c2475_sub_5_bo_201_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_202_pl : PLift (testOdd (bootStep2475 7 2475 4836) 4 149 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_202 : testOdd (bootStep2475 7 2475 4836) 4 149 = true := c2475_sub_5_bo_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_203_pl : PLift (testOdd (bootStep2475 7 2475 4836) 5 157 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_203 : testOdd (bootStep2475 7 2475 4836) 5 157 = true := c2475_sub_5_bo_203_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_204_pl : PLift (testOdd (bootStep2475 7 2475 4836) 7 167 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_204 : testOdd (bootStep2475 7 2475 4836) 7 167 = true := c2475_sub_5_bo_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_205_pl : PLift (testOdd (bootStep2475 7 2475 4836) 15 181 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_205 : testOdd (bootStep2475 7 2475 4836) 15 181 = true := c2475_sub_5_bo_205_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_5_bo_206_pl : PLift (testOdd (bootStep2475 7 2475 4836) 49 211 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_5_bo_206 : testOdd (bootStep2475 7 2475 4836) 49 211 = true := c2475_sub_5_bo_206_pl.down
theorem c2475_sub_5_bc_207 : testOdd (bootStep2475 7 2475 4836) 18 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bo_1 c2475_sub_5_bo_2
theorem c2475_sub_5_bc_208 : testOdd (bootStep2475 7 2475 4836) 19 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_207 c2475_sub_5_bo_12
theorem c2475_sub_5_bc_209 : testOdd (bootStep2475 7 2475 4836) 20 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_208 c2475_sub_5_bo_24
theorem c2475_sub_5_bc_210 : testOdd (bootStep2475 7 2475 4836) 21 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_209 c2475_sub_5_bo_25
theorem c2475_sub_5_bc_211 : testOdd (bootStep2475 7 2475 4836) 23 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_210 c2475_sub_5_bo_41
theorem c2475_sub_5_bc_212 : testOdd (bootStep2475 7 2475 4836) 24 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_211 c2475_sub_5_bo_42
theorem c2475_sub_5_bc_213 : testOdd (bootStep2475 7 2475 4836) 25 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_212 c2475_sub_5_bo_58
theorem c2475_sub_5_bc_214 : testOdd (bootStep2475 7 2475 4836) 27 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_213 c2475_sub_5_bo_72
theorem c2475_sub_5_bc_215 : testOdd (bootStep2475 7 2475 4836) 28 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_214 c2475_sub_5_bo_73
theorem c2475_sub_5_bc_216 : testOdd (bootStep2475 7 2475 4836) 29 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_215 c2475_sub_5_bo_85
theorem c2475_sub_5_bc_217 : testOdd (bootStep2475 7 2475 4836) 30 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_216 c2475_sub_5_bo_86
theorem c2475_sub_5_bc_218 : testOdd (bootStep2475 7 2475 4836) 31 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_217 c2475_sub_5_bo_98
theorem c2475_sub_5_bc_219 : testOdd (bootStep2475 7 2475 4836) 32 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_218 c2475_sub_5_bo_110
theorem c2475_sub_5_bc_220 : testOdd (bootStep2475 7 2475 4836) 33 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_219 c2475_sub_5_bo_111
theorem c2475_sub_5_bc_221 : testOdd (bootStep2475 7 2475 4836) 34 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_220 c2475_sub_5_bo_123
theorem c2475_sub_5_bc_222 : testOdd (bootStep2475 7 2475 4836) 35 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_221 c2475_sub_5_bo_133
theorem c2475_sub_5_bc_223 : testOdd (bootStep2475 7 2475 4836) 36 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_222 c2475_sub_5_bo_134
theorem c2475_sub_5_bc_224 : testOdd (bootStep2475 7 2475 4836) 38 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_223 c2475_sub_5_bo_144
theorem c2475_sub_5_bc_225 : testOdd (bootStep2475 7 2475 4836) 39 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_224 c2475_sub_5_bo_145
theorem c2475_sub_5_bc_226 : testOdd (bootStep2475 7 2475 4836) 40 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_225 c2475_sub_5_bo_153
theorem c2475_sub_5_bc_227 : testOdd (bootStep2475 7 2475 4836) 42 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_226 c2475_sub_5_bo_161
theorem c2475_sub_5_bc_228 : testOdd (bootStep2475 7 2475 4836) 43 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_227 c2475_sub_5_bo_162
theorem c2475_sub_5_bc_229 : testOdd (bootStep2475 7 2475 4836) 44 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_228 c2475_sub_5_bo_170
theorem c2475_sub_5_bc_230 : testOdd (bootStep2475 7 2475 4836) 45 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_229 c2475_sub_5_bo_171
theorem c2475_sub_5_bc_231 : testOdd (bootStep2475 7 2475 4836) 46 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_230 c2475_sub_5_bo_179
theorem c2475_sub_5_bc_232 : testOdd (bootStep2475 7 2475 4836) 47 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_231 c2475_sub_5_bo_187
theorem c2475_sub_5_bc_233 : testOdd (bootStep2475 7 2475 4836) 48 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_232 c2475_sub_5_bo_188
theorem c2475_sub_5_bc_234 : testOdd (bootStep2475 7 2475 4836) 50 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_233 c2475_sub_5_bo_196
theorem c2475_sub_5_bc_235 : testOdd (bootStep2475 7 2475 4836) 57 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_234 c2475_sub_5_bo_197
theorem c2475_sub_5_bc_236 : testOdd (bootStep2475 7 2475 4836) 59 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_235 c2475_sub_5_bo_198
theorem c2475_sub_5_bc_237 : testOdd (bootStep2475 7 2475 4836) 62 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_236 c2475_sub_5_bo_199
theorem c2475_sub_5_bc_238 : testOdd (bootStep2475 7 2475 4836) 63 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_237 c2475_sub_5_bo_200
theorem c2475_sub_5_bc_239 : testOdd (bootStep2475 7 2475 4836) 68 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_238 c2475_sub_5_bo_201
theorem c2475_sub_5_bc_240 : testOdd (bootStep2475 7 2475 4836) 72 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_239 c2475_sub_5_bo_202
theorem c2475_sub_5_bc_241 : testOdd (bootStep2475 7 2475 4836) 77 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_240 c2475_sub_5_bo_203
theorem c2475_sub_5_bc_242 : testOdd (bootStep2475 7 2475 4836) 84 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_241 c2475_sub_5_bo_204
theorem c2475_sub_5_bc_243 : testOdd (bootStep2475 7 2475 4836) 99 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_242 c2475_sub_5_bo_205
theorem c2475_sub_5_bc_244 : testOdd (bootStep2475 7 2475 4836) 148 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_5_bc_243 c2475_sub_5_bo_206
theorem c2475_eb_4 : boot2475 8 13 2475 4836 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_5_bc_244
theorem c2475_h1_3 : (Nat.ble 78000000000 2475 || (boot2475 8 13) 2475 4836) = true := or_right_true c2475_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_9_bo_1_pl : PLift (testOdd (bootStep2475 7 27225 53599) 35 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_9_bo_1 : testOdd (bootStep2475 7 27225 53599) 35 13 = true := c2475_sub_9_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_9_bo_2_pl : PLift (testOdd (bootStep2475 7 27225 53599) 40 83 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_9_bo_2 : testOdd (bootStep2475 7 27225 53599) 40 83 = true := c2475_sub_9_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_9_bo_3_pl : PLift (testOdd (bootStep2475 7 27225 53599) 111 163 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_9_bo_3 : testOdd (bootStep2475 7 27225 53599) 111 163 = true := c2475_sub_9_bo_3_pl.down
theorem c2475_sub_9_bc_4 : testOdd (bootStep2475 7 27225 53599) 75 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_9_bo_1 c2475_sub_9_bo_2
theorem c2475_sub_9_bc_5 : testOdd (bootStep2475 7 27225 53599) 186 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_9_bc_4 c2475_sub_9_bo_3
theorem c2475_eb_8 : boot2475 8 13 27225 53599 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_9_bc_5
theorem c2475_h1_7 : (Nat.ble 78000000000 27225 || (boot2475 8 13) 27225 53599) = true := or_right_true c2475_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_13_bo_1_pl : PLift (testOdd (bootStep2475 7 299475 589992) 39 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_13_bo_1 : testOdd (bootStep2475 7 299475 589992) 39 13 = true := c2475_sub_13_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_13_bo_2_pl : PLift (testOdd (bootStep2475 7 299475 589992) 89 91 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_13_bo_2 : testOdd (bootStep2475 7 299475 589992) 89 91 = true := c2475_sub_13_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_13_bo_3_pl : PLift (testOdd (bootStep2475 7 299475 589992) 67 269 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_13_bo_3 : testOdd (bootStep2475 7 299475 589992) 67 269 = true := c2475_sub_13_bo_3_pl.down
theorem c2475_sub_13_bc_4 : testOdd (bootStep2475 7 299475 589992) 128 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_13_bo_1 c2475_sub_13_bo_2
theorem c2475_sub_13_bc_5 : testOdd (bootStep2475 7 299475 589992) 195 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_13_bc_4 c2475_sub_13_bo_3
theorem c2475_eb_12 : boot2475 8 13 299475 589992 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_13_bc_5
theorem c2475_h1_11 : (Nat.ble 78000000000 299475 || (boot2475 8 13) 299475 589992) = true := or_right_true c2475_eb_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_h2_14_pl : PLift (powLoop 11 78000000000 (boot2475 8 13) 27 299475 589992 403 = true) := ⟨by decide +kernel⟩
theorem c2475_h2_14 : powLoop 11 78000000000 (boot2475 8 13) 27 299475 589992 403 = true := c2475_h2_14_pl.down
theorem c2475_h2_10 : powLoop 11 78000000000 (boot2475 8 13) 28 27225 53599 403 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_11 c2475_h2_14
theorem c2475_h2_6 : powLoop 11 78000000000 (boot2475 8 13) 29 2475 4836 403 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_7 c2475_h2_10
theorem c2475_p11_2 : powLoop 11 78000000000 (boot2475 8 13) 30 225 403 403 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_3 c2475_h2_6
theorem c2475_p5h1_1 : (Nat.ble 78000000000 225 || scanBoot2475_11 225 403) = true := or_right_true c2475_p11_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_1_pl : PLift (testOdd (bootStep2475 7 12375 24336) 23 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_1 : testOdd (bootStep2475 7 12375 24336) 23 13 = true := c2475_sub_20_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_6_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 61 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_6 : testOdd (bootStep2475 6 730125 1460160) 1200 61 = true := c2475_sub_20_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_7_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 2461 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_7 : testOdd (bootStep2475 6 730125 1460160) 1200 2461 = true := c2475_sub_20_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_8_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 4861 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_8 : testOdd (bootStep2475 6 730125 1460160) 1200 4861 = true := c2475_sub_20_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_9_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 7261 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_9 : testOdd (bootStep2475 6 730125 1460160) 1200 7261 = true := c2475_sub_20_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_10_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 9661 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_10 : testOdd (bootStep2475 6 730125 1460160) 1200 9661 = true := c2475_sub_20_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_11_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 12061 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_11 : testOdd (bootStep2475 6 730125 1460160) 1200 12061 = true := c2475_sub_20_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_12_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 14461 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_12 : testOdd (bootStep2475 6 730125 1460160) 1200 14461 = true := c2475_sub_20_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_13_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 16861 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_13 : testOdd (bootStep2475 6 730125 1460160) 1200 16861 = true := c2475_sub_20_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_14_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 19261 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_14 : testOdd (bootStep2475 6 730125 1460160) 1200 19261 = true := c2475_sub_20_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_15_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 21661 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_15 : testOdd (bootStep2475 6 730125 1460160) 1200 21661 = true := c2475_sub_20_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_16_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 24061 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_16 : testOdd (bootStep2475 6 730125 1460160) 1200 24061 = true := c2475_sub_20_bo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_17_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 26461 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_17 : testOdd (bootStep2475 6 730125 1460160) 1200 26461 = true := c2475_sub_20_bo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_18_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 28861 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_18 : testOdd (bootStep2475 6 730125 1460160) 1200 28861 = true := c2475_sub_20_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_19_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 31261 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_19 : testOdd (bootStep2475 6 730125 1460160) 1200 31261 = true := c2475_sub_20_bo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_20_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 33661 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_20 : testOdd (bootStep2475 6 730125 1460160) 1200 33661 = true := c2475_sub_20_bo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_21_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 36061 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_21 : testOdd (bootStep2475 6 730125 1460160) 1200 36061 = true := c2475_sub_20_bo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_22_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 38461 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_22 : testOdd (bootStep2475 6 730125 1460160) 1200 38461 = true := c2475_sub_20_bo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_23_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 40861 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_23 : testOdd (bootStep2475 6 730125 1460160) 1200 40861 = true := c2475_sub_20_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_24_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 43261 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_24 : testOdd (bootStep2475 6 730125 1460160) 1200 43261 = true := c2475_sub_20_bo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_25_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 1200 45661 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_25 : testOdd (bootStep2475 6 730125 1460160) 1200 45661 = true := c2475_sub_20_bo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_26_pl : PLift (testOdd (bootStep2475 6 730125 1460160) 309 48061 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_26 : testOdd (bootStep2475 6 730125 1460160) 309 48061 = true := c2475_sub_20_bo_26_pl.down
theorem c2475_sub_20_bc_27 : testOdd (bootStep2475 6 730125 1460160) 2400 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bo_6 c2475_sub_20_bo_7
theorem c2475_sub_20_bc_28 : testOdd (bootStep2475 6 730125 1460160) 3600 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_27 c2475_sub_20_bo_8
theorem c2475_sub_20_bc_29 : testOdd (bootStep2475 6 730125 1460160) 4800 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_28 c2475_sub_20_bo_9
theorem c2475_sub_20_bc_30 : testOdd (bootStep2475 6 730125 1460160) 6000 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_29 c2475_sub_20_bo_10
theorem c2475_sub_20_bc_31 : testOdd (bootStep2475 6 730125 1460160) 7200 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_30 c2475_sub_20_bo_11
theorem c2475_sub_20_bc_32 : testOdd (bootStep2475 6 730125 1460160) 8400 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_31 c2475_sub_20_bo_12
theorem c2475_sub_20_bc_33 : testOdd (bootStep2475 6 730125 1460160) 9600 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_32 c2475_sub_20_bo_13
theorem c2475_sub_20_bc_34 : testOdd (bootStep2475 6 730125 1460160) 10800 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_33 c2475_sub_20_bo_14
theorem c2475_sub_20_bc_35 : testOdd (bootStep2475 6 730125 1460160) 12000 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_34 c2475_sub_20_bo_15
theorem c2475_sub_20_bc_36 : testOdd (bootStep2475 6 730125 1460160) 13200 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_35 c2475_sub_20_bo_16
theorem c2475_sub_20_bc_37 : testOdd (bootStep2475 6 730125 1460160) 14400 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_36 c2475_sub_20_bo_17
theorem c2475_sub_20_bc_38 : testOdd (bootStep2475 6 730125 1460160) 15600 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_37 c2475_sub_20_bo_18
theorem c2475_sub_20_bc_39 : testOdd (bootStep2475 6 730125 1460160) 16800 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_38 c2475_sub_20_bo_19
theorem c2475_sub_20_bc_40 : testOdd (bootStep2475 6 730125 1460160) 18000 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_39 c2475_sub_20_bo_20
theorem c2475_sub_20_bc_41 : testOdd (bootStep2475 6 730125 1460160) 19200 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_40 c2475_sub_20_bo_21
theorem c2475_sub_20_bc_42 : testOdd (bootStep2475 6 730125 1460160) 20400 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_41 c2475_sub_20_bo_22
theorem c2475_sub_20_bc_43 : testOdd (bootStep2475 6 730125 1460160) 21600 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_42 c2475_sub_20_bo_23
theorem c2475_sub_20_bc_44 : testOdd (bootStep2475 6 730125 1460160) 22800 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_43 c2475_sub_20_bo_24
theorem c2475_sub_20_bc_45 : testOdd (bootStep2475 6 730125 1460160) 24000 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_44 c2475_sub_20_bo_25
theorem c2475_sub_20_bc_46 : testOdd (bootStep2475 6 730125 1460160) 24309 61 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_45 c2475_sub_20_bo_26
theorem c2475_sub_20_eb_5 : boot2475 7 61 730125 1460160 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_20_bc_46
theorem c2475_sub_20_bh1_4 : (Nat.ble 78000000000 730125 || (boot2475 7 (59+2)) 730125 1460160) = true := or_right_true c2475_sub_20_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bh2_47_pl : PLift (powLoop 59 78000000000 (boot2475 7 (59+2)) 29 730125 1460160 24336 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bh2_47 : powLoop 59 78000000000 (boot2475 7 (59+2)) 29 730125 1460160 24336 = true := c2475_sub_20_bh2_47_pl.down
theorem c2475_sub_20_bp59_3 : powLoop 59 78000000000 (boot2475 7 (59+2)) 30 12375 24336 24336 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_sub_20_bh1_4 c2475_sub_20_bh2_47
theorem c2475_sub_20_bo_2 : testOdd (bootStep2475 7 12375 24336) 1 59 = true := testOdd_one (or_right_true c2475_sub_20_bp59_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_48_pl : PLift (testOdd (bootStep2475 7 12375 24336) 6 61 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_48 : testOdd (bootStep2475 7 12375 24336) 6 61 = true := c2475_sub_20_bo_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_49_pl : PLift (testOdd (bootStep2475 7 12375 24336) 8 73 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_49 : testOdd (bootStep2475 7 12375 24336) 8 73 = true := c2475_sub_20_bo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_50_pl : PLift (testOdd (bootStep2475 7 12375 24336) 6 89 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_50 : testOdd (bootStep2475 7 12375 24336) 6 89 = true := c2475_sub_20_bo_50_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_51_pl : PLift (testOdd (bootStep2475 7 12375 24336) 4 101 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_51 : testOdd (bootStep2475 7 12375 24336) 4 101 = true := c2475_sub_20_bo_51_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_52_pl : PLift (testOdd (bootStep2475 7 12375 24336) 11 109 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_52 : testOdd (bootStep2475 7 12375 24336) 11 109 = true := c2475_sub_20_bo_52_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_53_pl : PLift (testOdd (bootStep2475 7 12375 24336) 46 131 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_53 : testOdd (bootStep2475 7 12375 24336) 46 131 = true := c2475_sub_20_bo_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_20_bo_54_pl : PLift (testOdd (bootStep2475 7 12375 24336) 69 223 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_20_bo_54 : testOdd (bootStep2475 7 12375 24336) 69 223 = true := c2475_sub_20_bo_54_pl.down
theorem c2475_sub_20_bc_55 : testOdd (bootStep2475 7 12375 24336) 24 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bo_1 c2475_sub_20_bo_2
theorem c2475_sub_20_bc_56 : testOdd (bootStep2475 7 12375 24336) 30 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_55 c2475_sub_20_bo_48
theorem c2475_sub_20_bc_57 : testOdd (bootStep2475 7 12375 24336) 38 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_56 c2475_sub_20_bo_49
theorem c2475_sub_20_bc_58 : testOdd (bootStep2475 7 12375 24336) 44 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_57 c2475_sub_20_bo_50
theorem c2475_sub_20_bc_59 : testOdd (bootStep2475 7 12375 24336) 48 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_58 c2475_sub_20_bo_51
theorem c2475_sub_20_bc_60 : testOdd (bootStep2475 7 12375 24336) 59 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_59 c2475_sub_20_bo_52
theorem c2475_sub_20_bc_61 : testOdd (bootStep2475 7 12375 24336) 105 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_60 c2475_sub_20_bo_53
theorem c2475_sub_20_bc_62 : testOdd (bootStep2475 7 12375 24336) 174 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_20_bc_61 c2475_sub_20_bo_54
theorem c2475_eb_19 : boot2475 8 13 12375 24336 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_20_bc_62
theorem c2475_h1_18 : (Nat.ble 78000000000 12375 || (boot2475 8 13) 12375 24336) = true := or_right_true c2475_eb_19
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_24_bo_1_pl : PLift (testOdd (bootStep2475 7 136125 269724) 57 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_24_bo_1 : testOdd (bootStep2475 7 136125 269724) 57 13 = true := c2475_sub_24_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_24_bo_2_pl : PLift (testOdd (bootStep2475 7 136125 269724) 23 127 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_24_bo_2 : testOdd (bootStep2475 7 136125 269724) 23 127 = true := c2475_sub_24_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_24_bo_3_pl : PLift (testOdd (bootStep2475 7 136125 269724) 60 173 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_24_bo_3 : testOdd (bootStep2475 7 136125 269724) 60 173 = true := c2475_sub_24_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_24_bo_4_pl : PLift (testOdd (bootStep2475 7 136125 269724) 124 293 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_24_bo_4 : testOdd (bootStep2475 7 136125 269724) 124 293 = true := c2475_sub_24_bo_4_pl.down
theorem c2475_sub_24_bc_5 : testOdd (bootStep2475 7 136125 269724) 80 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_24_bo_1 c2475_sub_24_bo_2
theorem c2475_sub_24_bc_6 : testOdd (bootStep2475 7 136125 269724) 140 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_24_bc_5 c2475_sub_24_bo_3
theorem c2475_sub_24_bc_7 : testOdd (bootStep2475 7 136125 269724) 264 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_24_bc_6 c2475_sub_24_bo_4
theorem c2475_eb_23 : boot2475 8 13 136125 269724 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_24_bc_7
theorem c2475_h1_22 : (Nat.ble 78000000000 136125 || (boot2475 8 13) 136125 269724) = true := or_right_true c2475_eb_23
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_h2_25_pl : PLift (powLoop 11 78000000000 (boot2475 8 13) 28 136125 269724 2028 = true) := ⟨by decide +kernel⟩
theorem c2475_h2_25 : powLoop 11 78000000000 (boot2475 8 13) 28 136125 269724 2028 = true := c2475_h2_25_pl.down
theorem c2475_h2_21 : powLoop 11 78000000000 (boot2475 8 13) 29 12375 24336 2028 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_22 c2475_h2_25
theorem c2475_p11_17 : powLoop 11 78000000000 (boot2475 8 13) 30 1125 2028 2028 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_18 c2475_h2_21
theorem c2475_p5h1_16 : (Nat.ble 78000000000 1125 || scanBoot2475_11 1125 2028) = true := or_right_true c2475_p11_17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_31_bo_1_pl : PLift (testOdd (bootStep2475 7 61875 121836) 35 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_31_bo_1 : testOdd (bootStep2475 7 61875 121836) 35 13 = true := c2475_sub_31_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_31_bo_2_pl : PLift (testOdd (bootStep2475 7 61875 121836) 58 83 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_31_bo_2 : testOdd (bootStep2475 7 61875 121836) 58 83 = true := c2475_sub_31_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_31_bo_3_pl : PLift (testOdd (bootStep2475 7 61875 121836) 96 199 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_31_bo_3 : testOdd (bootStep2475 7 61875 121836) 96 199 = true := c2475_sub_31_bo_3_pl.down
theorem c2475_sub_31_bc_4 : testOdd (bootStep2475 7 61875 121836) 93 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_31_bo_1 c2475_sub_31_bo_2
theorem c2475_sub_31_bc_5 : testOdd (bootStep2475 7 61875 121836) 189 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_31_bc_4 c2475_sub_31_bo_3
theorem c2475_eb_30 : boot2475 8 13 61875 121836 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_31_bc_5
theorem c2475_h1_29 : (Nat.ble 78000000000 61875 || (boot2475 8 13) 61875 121836) = true := or_right_true c2475_eb_30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_h1_33_pl : PLift ((Nat.ble 78000000000 680625 || (boot2475 8 13) 680625 1350349) = true) := ⟨by decide +kernel⟩
theorem c2475_h1_33 : (Nat.ble 78000000000 680625 || (boot2475 8 13) 680625 1350349) = true := c2475_h1_33_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_h2_34_pl : PLift (powLoop 11 78000000000 (boot2475 8 13) 28 680625 1350349 10153 = true) := ⟨by decide +kernel⟩
theorem c2475_h2_34 : powLoop 11 78000000000 (boot2475 8 13) 28 680625 1350349 10153 = true := c2475_h2_34_pl.down
theorem c2475_h2_32 : powLoop 11 78000000000 (boot2475 8 13) 29 61875 121836 10153 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_33 c2475_h2_34
theorem c2475_p11_28 : powLoop 11 78000000000 (boot2475 8 13) 30 5625 10153 10153 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_29 c2475_h2_32
theorem c2475_p5h1_27 : (Nat.ble 78000000000 5625 || scanBoot2475_11 5625 10153) = true := or_right_true c2475_p11_28
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_40_bo_1_pl : PLift (testOdd (bootStep2475 7 309375 609336) 39 13 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_40_bo_1 : testOdd (bootStep2475 7 309375 609336) 39 13 = true := c2475_sub_40_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_40_bo_2_pl : PLift (testOdd (bootStep2475 7 309375 609336) 95 91 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_40_bo_2 : testOdd (bootStep2475 7 309375 609336) 95 91 = true := c2475_sub_40_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_sub_40_bo_3_pl : PLift (testOdd (bootStep2475 7 309375 609336) 58 281 = true) := ⟨by decide +kernel⟩
theorem c2475_sub_40_bo_3 : testOdd (bootStep2475 7 309375 609336) 58 281 = true := c2475_sub_40_bo_3_pl.down
theorem c2475_sub_40_bc_4 : testOdd (bootStep2475 7 309375 609336) 134 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_40_bo_1 c2475_sub_40_bo_2
theorem c2475_sub_40_bc_5 : testOdd (bootStep2475 7 309375 609336) 192 13 = true := testOdd_split_eq (by decide) (by decide) c2475_sub_40_bc_4 c2475_sub_40_bo_3
theorem c2475_eb_39 : boot2475 8 13 309375 609336 = true := boot2475_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2475_sub_40_bc_5
theorem c2475_h1_38 : (Nat.ble 78000000000 309375 || (boot2475 8 13) 309375 609336) = true := or_right_true c2475_eb_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_h2_41_pl : PLift (powLoop 11 78000000000 (boot2475 8 13) 29 309375 609336 50778 = true) := ⟨by decide +kernel⟩
theorem c2475_h2_41 : powLoop 11 78000000000 (boot2475 8 13) 29 309375 609336 50778 = true := c2475_h2_41_pl.down
theorem c2475_p11_37 : powLoop 11 78000000000 (boot2475 8 13) 30 28125 50778 50778 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_h1_38 c2475_h2_41
theorem c2475_p5h1_36 : (Nat.ble 78000000000 28125 || scanBoot2475_11 28125 50778) = true := or_right_true c2475_p11_37
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_p5h1_43_pl : PLift ((Nat.ble 78000000000 140625 || scanBoot2475_11 140625 253903) = true) := ⟨by decide +kernel⟩
theorem c2475_p5h1_43 : (Nat.ble 78000000000 140625 || scanBoot2475_11 140625 253903) = true := c2475_p5h1_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2475_p5h2_44_pl : PLift (powLoop 5 78000000000 scanBoot2475_11 9 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem c2475_p5h2_44 : powLoop 5 78000000000 scanBoot2475_11 9 140625 253903 13 = true := c2475_p5h2_44_pl.down
theorem c2475_p5h2_42 : powLoop 5 78000000000 scanBoot2475_11 10 28125 50778 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_p5h1_43 c2475_p5h2_44
theorem c2475_p5h2_35 : powLoop 5 78000000000 scanBoot2475_11 11 5625 10153 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_p5h1_36 c2475_p5h2_42
theorem c2475_p5h2_26 : powLoop 5 78000000000 scanBoot2475_11 12 1125 2028 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_p5h1_27 c2475_p5h2_35
theorem c2475_p5h2_15 : powLoop 5 78000000000 scanBoot2475_11 13 225 403 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_p5h1_16 c2475_p5h2_26
theorem cert_boot2475 : powLoop 5 78000000000 scanBoot2475_11 14 45 78 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2475_p5h1_1 c2475_p5h2_15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_1_pl : PLift (testOdd (bootStep5445 7 5445 10374) 5 13 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_1 : testOdd (bootStep5445 7 5445 10374) 5 13 = true := c5445_sub_3_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_6_pl : PLift (testOdd (bootStep5445 6 125235 248976) 83 25 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_6 : testOdd (bootStep5445 6 125235 248976) 83 25 = true := c5445_sub_3_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_7_pl : PLift (testOdd (bootStep5445 6 125235 248976) 16 191 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_7 : testOdd (bootStep5445 6 125235 248976) 16 191 = true := c5445_sub_3_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_8_pl : PLift (testOdd (bootStep5445 6 125235 248976) 17 223 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_8 : testOdd (bootStep5445 6 125235 248976) 17 223 = true := c5445_sub_3_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_9_pl : PLift (testOdd (bootStep5445 6 125235 248976) 28 257 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_9 : testOdd (bootStep5445 6 125235 248976) 28 257 = true := c5445_sub_3_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_10_pl : PLift (testOdd (bootStep5445 6 125235 248976) 53 313 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_10 : testOdd (bootStep5445 6 125235 248976) 53 313 = true := c5445_sub_3_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_11_pl : PLift (testOdd (bootStep5445 6 125235 248976) 87 419 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_11 : testOdd (bootStep5445 6 125235 248976) 87 419 = true := c5445_sub_3_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_12_pl : PLift (testOdd (bootStep5445 6 125235 248976) 124 593 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_12 : testOdd (bootStep5445 6 125235 248976) 124 593 = true := c5445_sub_3_bo_12_pl.down
theorem c5445_sub_3_bc_13 : testOdd (bootStep5445 6 125235 248976) 99 25 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bo_6 c5445_sub_3_bo_7
theorem c5445_sub_3_bc_14 : testOdd (bootStep5445 6 125235 248976) 116 25 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_13 c5445_sub_3_bo_8
theorem c5445_sub_3_bc_15 : testOdd (bootStep5445 6 125235 248976) 144 25 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_14 c5445_sub_3_bo_9
theorem c5445_sub_3_bc_16 : testOdd (bootStep5445 6 125235 248976) 197 25 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_15 c5445_sub_3_bo_10
theorem c5445_sub_3_bc_17 : testOdd (bootStep5445 6 125235 248976) 284 25 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_16 c5445_sub_3_bo_11
theorem c5445_sub_3_bc_18 : testOdd (bootStep5445 6 125235 248976) 408 25 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_17 c5445_sub_3_bo_12
theorem c5445_sub_3_eb_5 : boot5445 7 25 125235 248976 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_3_bc_18
theorem c5445_sub_3_bh1_4 : (Nat.ble 78000000000 125235 || (boot5445 7 (23+2)) 125235 248976) = true := or_right_true c5445_sub_3_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bh2_19_pl : PLift (powLoop 23 78000000000 (boot5445 7 (23+2)) 29 125235 248976 10374 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bh2_19 : powLoop 23 78000000000 (boot5445 7 (23+2)) 29 125235 248976 10374 = true := c5445_sub_3_bh2_19_pl.down
theorem c5445_sub_3_bp23_3 : powLoop 23 78000000000 (boot5445 7 (23+2)) 30 5445 10374 10374 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_sub_3_bh1_4 c5445_sub_3_bh2_19
theorem c5445_sub_3_bo_2 : testOdd (bootStep5445 7 5445 10374) 1 23 = true := testOdd_one (or_right_true c5445_sub_3_bp23_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_20_pl : PLift (testOdd (bootStep5445 7 5445 10374) 2 25 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_20 : testOdd (bootStep5445 7 5445 10374) 2 25 = true := c5445_sub_3_bo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_25_pl : PLift (testOdd (bootStep5445 6 157905 311220) 30 31 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_25 : testOdd (bootStep5445 6 157905 311220) 30 31 = true := c5445_sub_3_bo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_26_pl : PLift (testOdd (bootStep5445 6 157905 311220) 74 91 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_26 : testOdd (bootStep5445 6 157905 311220) 74 91 = true := c5445_sub_3_bo_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_27_pl : PLift (testOdd (bootStep5445 6 157905 311220) 88 239 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_27 : testOdd (bootStep5445 6 157905 311220) 88 239 = true := c5445_sub_3_bo_27_pl.down
theorem c5445_sub_3_bc_28 : testOdd (bootStep5445 6 157905 311220) 104 31 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bo_25 c5445_sub_3_bo_26
theorem c5445_sub_3_bc_29 : testOdd (bootStep5445 6 157905 311220) 192 31 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_28 c5445_sub_3_bo_27
theorem c5445_sub_3_eb_24 : boot5445 7 31 157905 311220 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_3_bc_29
theorem c5445_sub_3_bh1_23 : (Nat.ble 78000000000 157905 || (boot5445 7 (29+2)) 157905 311220) = true := or_right_true c5445_sub_3_eb_24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bh2_30_pl : PLift (powLoop 29 78000000000 (boot5445 7 (29+2)) 29 157905 311220 10374 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bh2_30 : powLoop 29 78000000000 (boot5445 7 (29+2)) 29 157905 311220 10374 = true := c5445_sub_3_bh2_30_pl.down
theorem c5445_sub_3_bp29_22 : powLoop 29 78000000000 (boot5445 7 (29+2)) 30 5445 10374 10374 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_sub_3_bh1_23 c5445_sub_3_bh2_30
theorem c5445_sub_3_bo_21 : testOdd (bootStep5445 7 5445 10374) 1 29 = true := testOdd_one (or_right_true c5445_sub_3_bp29_22)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_35_pl : PLift (testOdd (bootStep5445 6 168795 331968) 32 33 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_35 : testOdd (bootStep5445 6 168795 331968) 32 33 = true := c5445_sub_3_bo_35_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_36_pl : PLift (testOdd (bootStep5445 6 168795 331968) 135 97 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_36 : testOdd (bootStep5445 6 168795 331968) 135 97 = true := c5445_sub_3_bo_36_pl.down
theorem c5445_sub_3_bc_37 : testOdd (bootStep5445 6 168795 331968) 167 33 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bo_35 c5445_sub_3_bo_36
theorem c5445_sub_3_eb_34 : boot5445 7 33 168795 331968 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_3_bc_37
theorem c5445_sub_3_bh1_33 : (Nat.ble 78000000000 168795 || (boot5445 7 (31+2)) 168795 331968) = true := or_right_true c5445_sub_3_eb_34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bh2_38_pl : PLift (powLoop 31 78000000000 (boot5445 7 (31+2)) 29 168795 331968 10374 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bh2_38 : powLoop 31 78000000000 (boot5445 7 (31+2)) 29 168795 331968 10374 = true := c5445_sub_3_bh2_38_pl.down
theorem c5445_sub_3_bp31_32 : powLoop 31 78000000000 (boot5445 7 (31+2)) 30 5445 10374 10374 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_sub_3_bh1_33 c5445_sub_3_bh2_38
theorem c5445_sub_3_bo_31 : testOdd (bootStep5445 7 5445 10374) 1 31 = true := testOdd_one (or_right_true c5445_sub_3_bp31_32)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_39_pl : PLift (testOdd (bootStep5445 7 5445 10374) 2 33 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_39 : testOdd (bootStep5445 7 5445 10374) 2 33 = true := c5445_sub_3_bo_39_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_44_pl : PLift (testOdd (bootStep5445 6 201465 394212) 31 39 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_44 : testOdd (bootStep5445 6 201465 394212) 31 39 = true := c5445_sub_3_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_45_pl : PLift (testOdd (bootStep5445 6 201465 394212) 91 101 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_45 : testOdd (bootStep5445 6 201465 394212) 91 101 = true := c5445_sub_3_bo_45_pl.down
theorem c5445_sub_3_bc_46 : testOdd (bootStep5445 6 201465 394212) 122 39 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bo_44 c5445_sub_3_bo_45
theorem c5445_sub_3_eb_43 : boot5445 7 39 201465 394212 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_3_bc_46
theorem c5445_sub_3_bh1_42 : (Nat.ble 78000000000 201465 || (boot5445 7 (37+2)) 201465 394212) = true := or_right_true c5445_sub_3_eb_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bh2_47_pl : PLift (powLoop 37 78000000000 (boot5445 7 (37+2)) 29 201465 394212 10374 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bh2_47 : powLoop 37 78000000000 (boot5445 7 (37+2)) 29 201465 394212 10374 = true := c5445_sub_3_bh2_47_pl.down
theorem c5445_sub_3_bp37_41 : powLoop 37 78000000000 (boot5445 7 (37+2)) 30 5445 10374 10374 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_sub_3_bh1_42 c5445_sub_3_bh2_47
theorem c5445_sub_3_bo_40 : testOdd (bootStep5445 7 5445 10374) 1 37 = true := testOdd_one (or_right_true c5445_sub_3_bp37_41)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_48_pl : PLift (testOdd (bootStep5445 7 5445 10374) 1 39 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_48 : testOdd (bootStep5445 7 5445 10374) 1 39 = true := c5445_sub_3_bo_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_53_pl : PLift (testOdd (bootStep5445 6 223245 435708) 54 43 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_53 : testOdd (bootStep5445 6 223245 435708) 54 43 = true := c5445_sub_3_bo_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_54_pl : PLift (testOdd (bootStep5445 6 223245 435708) 51 151 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_54 : testOdd (bootStep5445 6 223245 435708) 51 151 = true := c5445_sub_3_bo_54_pl.down
theorem c5445_sub_3_bc_55 : testOdd (bootStep5445 6 223245 435708) 105 43 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bo_53 c5445_sub_3_bo_54
theorem c5445_sub_3_eb_52 : boot5445 7 43 223245 435708 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_3_bc_55
theorem c5445_sub_3_bh1_51 : (Nat.ble 78000000000 223245 || (boot5445 7 (41+2)) 223245 435708) = true := or_right_true c5445_sub_3_eb_52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bh2_56_pl : PLift (powLoop 41 78000000000 (boot5445 7 (41+2)) 29 223245 435708 10374 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bh2_56 : powLoop 41 78000000000 (boot5445 7 (41+2)) 29 223245 435708 10374 = true := c5445_sub_3_bh2_56_pl.down
theorem c5445_sub_3_bp41_50 : powLoop 41 78000000000 (boot5445 7 (41+2)) 30 5445 10374 10374 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_sub_3_bh1_51 c5445_sub_3_bh2_56
theorem c5445_sub_3_bo_49 : testOdd (bootStep5445 7 5445 10374) 1 41 = true := testOdd_one (or_right_true c5445_sub_3_bp41_50)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_57_pl : PLift (testOdd (bootStep5445 7 5445 10374) 2 43 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_57 : testOdd (bootStep5445 7 5445 10374) 2 43 = true := c5445_sub_3_bo_57_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_58_pl : PLift (testOdd (bootStep5445 7 5445 10374) 1 47 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_58 : testOdd (bootStep5445 7 5445 10374) 1 47 = true := c5445_sub_3_bo_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_59_pl : PLift (testOdd (bootStep5445 7 5445 10374) 5 49 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_59 : testOdd (bootStep5445 7 5445 10374) 5 49 = true := c5445_sub_3_bo_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_60_pl : PLift (testOdd (bootStep5445 7 5445 10374) 7 59 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_60 : testOdd (bootStep5445 7 5445 10374) 7 59 = true := c5445_sub_3_bo_60_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_3_bo_61_pl : PLift (testOdd (bootStep5445 7 5445 10374) 41 73 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_3_bo_61 : testOdd (bootStep5445 7 5445 10374) 41 73 = true := c5445_sub_3_bo_61_pl.down
theorem c5445_sub_3_bc_62 : testOdd (bootStep5445 7 5445 10374) 6 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bo_1 c5445_sub_3_bo_2
theorem c5445_sub_3_bc_63 : testOdd (bootStep5445 7 5445 10374) 8 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_62 c5445_sub_3_bo_20
theorem c5445_sub_3_bc_64 : testOdd (bootStep5445 7 5445 10374) 9 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_63 c5445_sub_3_bo_21
theorem c5445_sub_3_bc_65 : testOdd (bootStep5445 7 5445 10374) 10 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_64 c5445_sub_3_bo_31
theorem c5445_sub_3_bc_66 : testOdd (bootStep5445 7 5445 10374) 12 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_65 c5445_sub_3_bo_39
theorem c5445_sub_3_bc_67 : testOdd (bootStep5445 7 5445 10374) 13 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_66 c5445_sub_3_bo_40
theorem c5445_sub_3_bc_68 : testOdd (bootStep5445 7 5445 10374) 14 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_67 c5445_sub_3_bo_48
theorem c5445_sub_3_bc_69 : testOdd (bootStep5445 7 5445 10374) 15 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_68 c5445_sub_3_bo_49
theorem c5445_sub_3_bc_70 : testOdd (bootStep5445 7 5445 10374) 17 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_69 c5445_sub_3_bo_57
theorem c5445_sub_3_bc_71 : testOdd (bootStep5445 7 5445 10374) 18 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_70 c5445_sub_3_bo_58
theorem c5445_sub_3_bc_72 : testOdd (bootStep5445 7 5445 10374) 23 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_71 c5445_sub_3_bo_59
theorem c5445_sub_3_bc_73 : testOdd (bootStep5445 7 5445 10374) 30 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_72 c5445_sub_3_bo_60
theorem c5445_sub_3_bc_74 : testOdd (bootStep5445 7 5445 10374) 71 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_3_bc_73 c5445_sub_3_bo_61
theorem c5445_eb_2 : boot5445 8 13 5445 10374 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_3_bc_74
theorem c5445_h1_1 : (Nat.ble 78000000000 5445 || (boot5445 8 13) 5445 10374) = true := or_right_true c5445_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_1_pl : PLift (testOdd (bootStep5445 7 59895 114192) 9 13 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_1 : testOdd (bootStep5445 7 59895 114192) 9 13 = true := c5445_sub_7_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_2_pl : PLift (testOdd (bootStep5445 7 59895 114192) 3 31 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_2 : testOdd (bootStep5445 7 59895 114192) 3 31 = true := c5445_sub_7_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_3_pl : PLift (testOdd (bootStep5445 7 59895 114192) 2 37 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_3 : testOdd (bootStep5445 7 59895 114192) 2 37 = true := c5445_sub_7_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_4_pl : PLift (testOdd (bootStep5445 7 59895 114192) 1 41 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_4 : testOdd (bootStep5445 7 59895 114192) 1 41 = true := c5445_sub_7_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_5_pl : PLift (testOdd (bootStep5445 7 59895 114192) 2 43 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_5 : testOdd (bootStep5445 7 59895 114192) 2 43 = true := c5445_sub_7_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_6_pl : PLift (testOdd (bootStep5445 7 59895 114192) 3 47 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_6 : testOdd (bootStep5445 7 59895 114192) 3 47 = true := c5445_sub_7_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_7_pl : PLift (testOdd (bootStep5445 7 59895 114192) 9 53 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_7 : testOdd (bootStep5445 7 59895 114192) 9 53 = true := c5445_sub_7_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_sub_7_bo_8_pl : PLift (testOdd (bootStep5445 7 59895 114192) 42 71 = true) := ⟨by decide +kernel⟩
theorem c5445_sub_7_bo_8 : testOdd (bootStep5445 7 59895 114192) 42 71 = true := c5445_sub_7_bo_8_pl.down
theorem c5445_sub_7_bc_9 : testOdd (bootStep5445 7 59895 114192) 12 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bo_1 c5445_sub_7_bo_2
theorem c5445_sub_7_bc_10 : testOdd (bootStep5445 7 59895 114192) 14 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bc_9 c5445_sub_7_bo_3
theorem c5445_sub_7_bc_11 : testOdd (bootStep5445 7 59895 114192) 15 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bc_10 c5445_sub_7_bo_4
theorem c5445_sub_7_bc_12 : testOdd (bootStep5445 7 59895 114192) 17 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bc_11 c5445_sub_7_bo_5
theorem c5445_sub_7_bc_13 : testOdd (bootStep5445 7 59895 114192) 20 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bc_12 c5445_sub_7_bo_6
theorem c5445_sub_7_bc_14 : testOdd (bootStep5445 7 59895 114192) 29 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bc_13 c5445_sub_7_bo_7
theorem c5445_sub_7_bc_15 : testOdd (bootStep5445 7 59895 114192) 71 13 = true := testOdd_split_eq (by decide) (by decide) c5445_sub_7_bc_14 c5445_sub_7_bo_8
theorem c5445_eb_6 : boot5445 8 13 59895 114192 = true := boot5445_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c5445_sub_7_bc_15
theorem c5445_h1_5 : (Nat.ble 78000000000 59895 || (boot5445 8 13) 59895 114192) = true := or_right_true c5445_eb_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c5445_h2_8_pl : PLift (powLoop 11 78000000000 (boot5445 8 13) 8 59895 114192 78 = true) := ⟨by decide +kernel⟩
theorem c5445_h2_8 : powLoop 11 78000000000 (boot5445 8 13) 8 59895 114192 78 = true := c5445_h2_8_pl.down
theorem c5445_h2_4 : powLoop 11 78000000000 (boot5445 8 13) 9 5445 10374 78 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_h1_5 c5445_h2_8
theorem cert_boot5445 : powLoop 11 78000000000 (boot5445 8 13) 10 495 936 78 = true := powLoop_split_eq (by decide) (by decide) (by decide) c5445_h1_1 c5445_h2_4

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


set_option maxHeartbeats 1200000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (_h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (h11b : 11 ∣ b)
    (hne11 : ¬ (b.factorization 5 = 1 ∧ b.factorization 11 = 1))
    (hodd_ex : Odd (b.factorization 5) ∨ Odd (b.factorization 11))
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

  have h3_E : 3 ∣ ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) := by
    have h3_sig : 3 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]
      rcases hodd_ex with ho5 | ho11
      · have h3p := three_dvd_powerSum_of_odd (by decide : 5 % 3 = 2) (hv5_fac ▸ ho5)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3p _) _) _
      · have h3p := three_dvd_powerSum_of_odd (by decide : 11 % 3 = 2) (hv11_fac ▸ ho11)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3p _) _
    exact Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right three_n 2)
  have hng : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ∉ gaps495 := by
    intro hg
    simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases h2_E with ⟨k2, hk2⟩; rcases h3_E with ⟨k3, hk3⟩; omega
  by_cases hv5_2 : 2 ≤ v5
  · -- Branch 2a: v5 >= 2, v11 >= 1 (base 2475)
    obtain ⟨hcov, hle, hbk⟩ := seed_to_cov seed2475_pl.down
    have hbase : Scaled32 gaps495 2475 := ⟨2338, hle, hcov⟩
    have hgb : ∀ z ∈ gaps495, z ≤ 22 := by decide
    have s5 := lift_powers32 (dvd_refl _) (by decide) hbase Nat.prime_five
      (small_reserve_gen hgb Nat.prime_five (hbk 5 (by decide)) (by decide)) (v5 - 2)
    have s11 := lift_powers32 (dvd_mul_right 2475 (5^(v5 - 2))) (Nat.mul_pos (by decide) (by positivity)) s5
      (by decide : Nat.Prime 11) (small_reserve_gen hgb (by decide) (hbk 11 (by decide)) (by decide)) (v11 - 1)
    have hsc0 : Scaled32 gaps495 (9 * 5^v5 * 11^v11) := by
      have e5 : 5^v5 = 25 * 5^(v5 - 2) := by rw [show (25 : ℕ) = 5^2 by decide, ← pow_add, show 2 + (v5 - 2) = v5 by omega]
      have e11 : 11^v11 = 11 * 11^(v11 - 1) := by rw [← pow_succ', show v11 - 1 + 1 = v11 by omega]
      rw [e5, e11]; convert s11 using 1; ring
    have hfuel : 78000000000 ≤ 9 * 5^v5 * 11^v11 * 9^8 := by
      have h5p : 25 ≤ 5^v5 := by rw [show (25 : ℕ) = 5^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv5_2
      have h11p : 11 ≤ 11^v11 := Nat.le_self_pow (by omega) 11
      have h1 : 2475 ≤ 9 * 5^v5 * 11^v11 := by
        calc 2475 = 9 * 25 * 11 := by decide
          _ ≤ 9 * 5^v5 * 11^v11 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5p) h11p
      nlinarith [show (2475 * 9^8 : ℕ) ≥ 78000000000 by decide]
    have hok : 9 * 5^v5 * 11^v11 < 78000000000 → boot2475 8 13 (9 * 5^v5 * 11^v11) (13 * powerSum 5 v5 * powerSum 11 v11) = true := by
      intro hlt
      have hv5_lt : 9 * 5^v5 < 78000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
      have hv5_le14 : v5 - 1 ≤ 14 := by
        by_contra! bad
        have hge : 9 * 5^15 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
        exact (by norm_num : ¬ 9 * 5^15 < 78000000000) (hge.trans_lt hv5_lt)
      have hb5 := powers2_sound (by decide : 5 ≤ 5) hv5_2 (by decide : 0 < 9) hv5_le14 hv5_lt
        (by decide) (by decide) cert_boot2475
      exact powers_sound (by decide : 5 ≤ 11) hv11 (by positivity) (by decide) hlt hb5
    obtain ⟨u, hu, hcov_n⟩ := scale_tail_2475 hsc0 hmp hprefix le_rfl tail2 lu hfuel hok hnlt_m hab_m hprim_m
    rw [← ne] at hu hcov_n
    exact hcov_n _ (by omega) hng
  · -- Branch 2b: v5 = 1, v11 >= 2 (base 5445)
    have hv5_1 : v5 = 1 := by omega
    have hv11_2 : 2 ≤ v11 := by omega
    subst hv5_1
    obtain ⟨hcov, hle, hbk⟩ := seed_to_cov seed5445_pl.down
    have hbase : Scaled32 gaps495 5445 := ⟨4906, hle, hcov⟩
    have hgb : ∀ z ∈ gaps495, z ≤ 22 := by decide
    have s11 := lift_powers32 (dvd_refl _) (by decide) hbase (by decide : Nat.Prime 11)
      (small_reserve_gen hgb (by decide) (hbk 11 (by decide)) (by decide)) (v11 - 2)
    have hsc0 : Scaled32 gaps495 (9 * 5^1 * 11^v11) := by
      have e11 : 11^v11 = 121 * 11^(v11 - 2) := by
        rw [show (121 : ℕ) = 11^2 by decide, ← pow_add, show 2 + (v11 - 2) = v11 by omega]
      rw [e11]; convert s11 using 1; ring
    have hfuel : 78000000000 ≤ 9 * 5^1 * 11^v11 * 9^8 := by
      have h11p : 121 ≤ 11^v11 := by rw [show (121 : ℕ) = 11^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv11_2
      have h1 : 5445 ≤ 9 * 5^1 * 11^v11 := by
        calc 5445 = 9 * 5^1 * 121 := by decide
          _ ≤ 9 * 5^1 * 11^v11 := Nat.mul_le_mul_left _ h11p
      nlinarith [show (5445 * 9^8 : ℕ) ≥ 78000000000 by decide]
    have hok : 9 * 5^1 * 11^v11 < 78000000000 → boot5445 8 13 (9 * 5^1 * 11^v11) (13 * powerSum 5 1 * powerSum 11 v11) = true := by
      intro hlt
      have hv11_le10 : v11 - 1 ≤ 10 := by
        by_contra! bad
        have hge : 45 * 11^11 ≤ 9 * 5^1 * 11^v11 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 11) (show 11 ≤ v11 by omega)
          linarith [show 9 * 5^1 * 11^v11 = 45 * 11^v11 by ring, Nat.mul_le_mul_left 45 this]
        exact (by norm_num : ¬ 45 * 11^11 < 78000000000) (hge.trans_lt hlt)
      have hres := powers2_sound (by decide : 5 ≤ 11) hv11_2 (by decide : 0 < 45) hv11_le10
        (by simpa only [show (9 * 5^1 : ℕ) = 45 by decide] using hlt)
        (by decide) (by decide) cert_boot5445
      simpa only [show (9 * 5^1 : ℕ) = 45 by decide, show 13 * powerSum 5 1 = 78 by decide] using hres
    obtain ⟨u, hu, hcov_n⟩ := scale_tail_5445 hsc0 hmp hprefix le_rfl tail2 lu hfuel hok hnlt_m hab_m hprim_m
    rw [← ne] at hu hcov_n
    exact hcov_n _ (by omega) hng

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro b q hv3 h5b hne5 h6 hn7b h11b hne11 hodd_ex hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b h11b hne11 hodd_ex hb hq largest bound odd abundant primitive three_n hgt4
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
